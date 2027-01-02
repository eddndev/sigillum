namespace Sigillum

/-- Target architecture pointer width in bytes (32-bit or 64-bit). -/
inductive PtrWidth where
  | w32
  | w64
  deriving DecidableEq, Repr

namespace PtrWidth

def bytes : PtrWidth → Nat
  | .w32 => 4
  | .w64 => 8

def bits (w : PtrWidth) : Nat := w.bytes * 8

theorem bytes_pos (w : PtrWidth) : 0 < w.bytes := by
  cases w <;> decide

end PtrWidth

/-- Fixed-width or pointer-sized machine integer width. -/
inductive IntWidth where
  | b8
  | b16
  | b32
  | b64
  | ptr
  deriving DecidableEq, Repr

namespace IntWidth

def bytes (w : PtrWidth) : IntWidth → Nat
  | .b8 => 1
  | .b16 => 2
  | .b32 => 4
  | .b64 => 8
  | .ptr => w.bytes

def bits (w : PtrWidth) (iw : IntWidth) : Nat := iw.bytes w * 8

theorem bytes_pos (w : PtrWidth) (iw : IntWidth) : 0 < iw.bytes w := by
  cases iw <;> cases w <;> decide

end IntWidth

/-- Machine integer signedness. -/
inductive Signedness where
  | unsigned
  | signed
  deriving DecidableEq, Repr

/-- Exact representable minimum value for a machine integer type. -/
def intMin (s : Signedness) (w : PtrWidth) (iw : IntWidth) : Int :=
  match s with
  | .unsigned => 0
  | .signed => -(Int.ofNat (2 ^ (iw.bits w - 1)))

/-- Exact representable maximum value for a machine integer type. -/
def intMax (s : Signedness) (w : PtrWidth) (iw : IntWidth) : Int :=
  match s with
  | .unsigned => Int.ofNat (2 ^ (iw.bits w)) - 1
  | .signed => Int.ofNat (2 ^ (iw.bits w - 1)) - 1

/-- In-bounds predicate automatically injected into the logical context Φ. -/
def inBounds (s : Signedness) (w : PtrWidth) (iw : IntWidth) (x : Int) : Prop :=
  intMin s w iw ≤ x ∧ x ≤ intMax s w iw

/-- Erased mathematical sorts (`Sort_spec`, zero runtime representation). -/
inductive SortSpec where
  | unit
  | bool
  | int
  | nat
  | prop
  | seq (elem : SortSpec)
  | record (fields : List SortSpec)
  | sum (variants : List (List SortSpec))
  deriving Repr

/-- Executable low-level machine types (`Ty_exec`, deterministic bare-metal layout). -/
inductive TyExec where
  | unit
  | never
  | bool
  | int (sign : Signedness) (width : IntWidth)
  | array (elem : TyExec) (len : Nat)
  | tuple (fields : List TyExec)
  | structTy (copyAttr : Bool) (fields : List TyExec)
  | enumTy (copyAttr : Bool) (variants : List (List TyExec))
  | ref (inner : TyExec)
  | mutRef (inner : TyExec)
  | sliceRef (elem : TyExec)
  | mutSliceRef (elem : TyExec)
  | rawPtr (isMut : Bool) (inner : TyExec)
  deriving Repr

/-- Round `offset` up to the next multiple of `align`. -/
def alignUp (offset align : Nat) : Nat :=
  if align == 0 then offset else ((offset + align - 1) / align) * align

theorem alignUp_ge (offset align : Nat) (h : 0 < align) :
    offset ≤ alignUp offset align := by
  have hne : (align == 0) = false := by
    cases align with
    | zero => omega
    | succ _ => rfl
  simp only [alignUp, hne, Bool.false_eq_true, ↓reduceIte]
  have hmod := Nat.div_add_mod (offset + align - 1) align
  have hlt := Nat.mod_lt (offset + align - 1) h
  have hmul : align * ((offset + align - 1) / align) =
      ((offset + align - 1) / align) * align := Nat.mul_comm _ _
  omega

theorem alignUp_dvd (offset align : Nat) (h : 0 < align) :
    align ∣ alignUp offset align := by
  have hne : (align == 0) = false := by
    cases align with
    | zero => omega
    | succ _ => rfl
  simp only [alignUp, hne, Bool.false_eq_true, ↓reduceIte]
  exact Nat.dvd_mul_left align ((offset + align - 1) / align)

mutual

/-- Canonical logical view sort `τ#` produced by the postfix `@` operator. -/
def TyExec.viewSort : TyExec → SortSpec
  | .unit => .unit
  | .never => .unit
  | .bool => .bool
  | .int _ _ => .int
  | .array elem _ => .seq (elem.viewSort)
  | .tuple fs => .record (viewSortList fs)
  | .structTy _ fs => .record (viewSortList fs)
  | .enumTy _ vs => .sum (viewSortVariants vs)
  | .ref inner => inner.viewSort
  | .mutRef inner => inner.viewSort
  | .sliceRef elem => .seq (elem.viewSort)
  | .mutSliceRef elem => .seq (elem.viewSort)
  | .rawPtr _ _ => .int

def viewSortList : List TyExec → List SortSpec
  | [] => []
  | t :: ts => t.viewSort :: viewSortList ts

def viewSortVariants : List (List TyExec) → List (List SortSpec)
  | [] => []
  | v :: vs => viewSortList v :: viewSortVariants vs

end

mutual

/-- Decidable `Copy` vs affine `Move` partition (Section 2.2). -/
def TyExec.isCopy : TyExec → Bool
  | .unit => true
  | .never => true
  | .bool => true
  | .int _ _ => true
  | .array elem _ => elem.isCopy
  | .tuple fs => allCopy fs
  | .structTy copyAttr fs => copyAttr && allCopy fs
  | .enumTy copyAttr vs => copyAttr && allVariantsCopy vs
  | .ref _ => true
  | .mutRef _ => false
  | .sliceRef _ => true
  | .mutSliceRef _ => false
  | .rawPtr _ _ => true

def allCopy : List TyExec → Bool
  | [] => true
  | t :: ts => t.isCopy && allCopy ts

def allVariantsCopy : List (List TyExec) → Bool
  | [] => true
  | v :: vs => allCopy v && allVariantsCopy vs

end

theorem mutRef_not_copy (t : TyExec) : (TyExec.mutRef t).isCopy = false := rfl

theorem mutSliceRef_not_copy (t : TyExec) : (TyExec.mutSliceRef t).isCopy = false := rfl

theorem sharedRef_is_copy (t : TyExec) : (TyExec.ref t).isCopy = true := rfl

theorem struct_default_move (fs : List TyExec) :
    (TyExec.structTy false fs).isCopy = false := rfl

theorem enum_default_move (vs : List (List TyExec)) :
    (TyExec.enumTy false vs).isCopy = false := rfl

/-- `Copy`-heredity for field lists: every field of an `allCopy` list is `Copy`. -/
theorem allCopy_of_getElem? {fs : List TyExec} {idx : Nat} {t : TyExec}
    (hall : allCopy fs = true) (hget : fs[idx]? = some t) :
    t.isCopy = true := by
  induction fs generalizing idx with
  | nil =>
      simp at hget
  | cons f rest ih =>
      simp only [allCopy, Bool.and_eq_true] at hall
      cases idx with
      | zero =>
          simp at hget
          subst hget
          exact hall.1
      | succ k =>
          simp at hget
          exact ih hall.2 hget

/-- `Copy`-heredity for structs: every field of a `Copy` struct is `Copy`. -/
theorem copy_struct_field_isCopy {copyAttr : Bool} {fs : List TyExec} {idx : Nat} {t : TyExec}
    (hcopy : (TyExec.structTy copyAttr fs).isCopy = true)
    (hget : fs[idx]? = some t) :
    t.isCopy = true := by
  simp only [TyExec.isCopy, Bool.and_eq_true] at hcopy
  exact allCopy_of_getElem? hcopy.2 hget

/-- `Copy`-heredity for variant tables: every variant of an `allVariantsCopy` enum has `allCopy` payload. -/
theorem allVariantsCopy_of_getElem? {vs : List (List TyExec)} {tag : Nat} {payload : List TyExec}
    (hall : allVariantsCopy vs = true) (hget : vs[tag]? = some payload) :
    allCopy payload = true := by
  induction vs generalizing tag with
  | nil =>
      simp at hget
  | cons v rest ih =>
      simp only [allVariantsCopy, Bool.and_eq_true] at hall
      cases tag with
      | zero =>
          simp at hget
          subst hget
          exact hall.1
      | succ k =>
          simp at hget
          exact ih hall.2 hget

/-- `Copy`-heredity for enums: every payload element of every variant of a `Copy` enum is `Copy`. -/
theorem copy_enum_payload_isCopy {copyAttr : Bool} {vs : List (List TyExec)}
    {tag idx : Nat} {payload : List TyExec} {t : TyExec}
    (hcopy : (TyExec.enumTy copyAttr vs).isCopy = true)
    (hv : vs[tag]? = some payload)
    (hf : payload[idx]? = some t) :
    t.isCopy = true := by
  simp only [TyExec.isCopy, Bool.and_eq_true] at hcopy
  exact allCopy_of_getElem? (allVariantsCopy_of_getElem? hcopy.2 hv) hf

mutual

/-- Deterministic alignment `alignof(τ)` in bytes. -/
def TyExec.alignof (w : PtrWidth) : TyExec → Nat
  | .unit => 1
  | .never => 1
  | .bool => 1
  | .int _ iw => iw.bytes w
  | .array elem _ => elem.alignof w
  | .tuple fs => alignofList w fs
  | .structTy _ fs => alignofList w fs
  | .enumTy _ vs => max 4 (alignofVariants w vs)
  | .ref _ => w.bytes
  | .mutRef _ => w.bytes
  | .sliceRef _ => w.bytes
  | .mutSliceRef _ => w.bytes
  | .rawPtr _ _ => w.bytes

def alignofList (w : PtrWidth) : List TyExec → Nat
  | [] => 1
  | t :: ts => max (t.alignof w) (alignofList w ts)

def alignofVariants (w : PtrWidth) : List (List TyExec) → Nat
  | [] => 1
  | v :: vs => max (alignofList w v) (alignofVariants w vs)

end

mutual

/-- Deterministic `repr(C)` size `sizeof(τ)` in bytes. -/
def TyExec.sizeof (w : PtrWidth) : TyExec → Nat
  | .unit => 0
  | .never => 0
  | .bool => 1
  | .int _ iw => iw.bytes w
  | .array elem len => len * elem.sizeof w
  | .tuple fs => alignUp (fieldsRawSize w 0 fs) (alignofList w fs)
  | .structTy _ fs => alignUp (fieldsRawSize w 0 fs) (alignofList w fs)
  | .enumTy _ vs =>
      let payloadAlign := alignofVariants w vs
      let enumAlign := max 4 payloadAlign
      let payloadOffset := alignUp 4 payloadAlign
      alignUp (payloadOffset + maxVariantSize w vs) enumAlign
  | .ref _ => w.bytes
  | .mutRef _ => w.bytes
  | .sliceRef _ => 2 * w.bytes
  | .mutSliceRef _ => 2 * w.bytes
  | .rawPtr _ _ => w.bytes

def fieldsRawSize (w : PtrWidth) (acc : Nat) : List TyExec → Nat
  | [] => acc
  | t :: ts =>
      let aligned := alignUp acc (t.alignof w)
      fieldsRawSize w (aligned + t.sizeof w) ts

def maxVariantSize (w : PtrWidth) : List (List TyExec) → Nat
  | [] => 0
  | v :: vs =>
      let vSize := alignUp (fieldsRawSize w 0 v) (alignofList w v)
      max vSize (maxVariantSize w vs)

end

mutual

/-- Every executable type has strictly positive alignment. -/
theorem TyExec.alignof_pos (w : PtrWidth) : ∀ t : TyExec, 0 < t.alignof w
  | .unit => Nat.zero_lt_one
  | .never => Nat.zero_lt_one
  | .bool => Nat.zero_lt_one
  | .int _ iw => IntWidth.bytes_pos w iw
  | .array elem _ => elem.alignof_pos w
  | .tuple fs => alignofList_pos w fs
  | .structTy _ fs => alignofList_pos w fs
  | .enumTy _ vs => by
      simp only [TyExec.alignof]
      omega
  | .ref _ => PtrWidth.bytes_pos w
  | .mutRef _ => PtrWidth.bytes_pos w
  | .sliceRef _ => PtrWidth.bytes_pos w
  | .mutSliceRef _ => PtrWidth.bytes_pos w
  | .rawPtr _ _ => PtrWidth.bytes_pos w

theorem alignofList_pos (w : PtrWidth) : ∀ fs : List TyExec, 0 < alignofList w fs
  | [] => Nat.zero_lt_one
  | t :: ts => by
      simp only [alignofList]
      have ht := t.alignof_pos w
      omega

end

theorem alignofVariants_pos (w : PtrWidth) : ∀ vs : List (List TyExec), 0 < alignofVariants w vs
  | [] => Nat.zero_lt_one
  | v :: vs => by
      simp only [alignofVariants]
      have hv := alignofList_pos w v
      omega

/-- Every executable type's `repr(C)` size is an exact multiple of its alignment. -/
theorem TyExec.alignof_dvd_sizeof (w : PtrWidth) : ∀ t : TyExec, t.alignof w ∣ t.sizeof w
  | .unit => Nat.dvd_zero 1
  | .never => Nat.dvd_zero 1
  | .bool => Nat.dvd_refl 1
  | .int _ iw => Nat.dvd_refl (iw.bytes w)
  | .array elem len => Nat.dvd_mul_left_of_dvd (elem.alignof_dvd_sizeof w) len
  | .tuple fs => alignUp_dvd _ _ (alignofList_pos w fs)
  | .structTy _ fs => alignUp_dvd _ _ (alignofList_pos w fs)
  | .enumTy copyAttr vs => alignUp_dvd _ _ ((TyExec.enumTy copyAttr vs).alignof_pos w)
  | .ref _ => Nat.dvd_refl w.bytes
  | .mutRef _ => Nat.dvd_refl w.bytes
  | .sliceRef _ => Nat.dvd_mul_left w.bytes 2
  | .mutSliceRef _ => Nat.dvd_mul_left w.bytes 2
  | .rawPtr _ _ => Nat.dvd_refl w.bytes

/-- Sanity check: unit-only enum on 64-bit has alignment 4 and size 4 (`u32` discriminant only). -/
example :
    let unitEnum := TyExec.enumTy true [[], [], []]
    unitEnum.alignof .w64 = 4 ∧ unitEnum.sizeof .w64 = 4 := by
  decide

/-- Sanity check: `SearchResult { Found(usize), NotFound(usize) }` on 64-bit has alignment 8 and size 16. -/
example :
    let usizeTy := TyExec.int .unsigned .ptr
    let searchResult := TyExec.enumTy true [[usizeTy], [usizeTy]]
    searchResult.alignof .w64 = 8 ∧ searchResult.sizeof .w64 = 16 := by
  decide

/-- Sanity check: padded mixed variant enum (`[u32; 3]` vs `u64`) on 64-bit has alignment 8 and size 24. -/
example :
    let arrU32x3 := TyExec.array (.int .unsigned .b32) 3
    let u64Ty := TyExec.int .unsigned .b64
    let mixedEnum := TyExec.enumTy false [[arrU32x3], [u64Ty]]
    mixedEnum.alignof .w64 = 8 ∧ mixedEnum.sizeof .w64 = 24 := by
  decide

end Sigillum
