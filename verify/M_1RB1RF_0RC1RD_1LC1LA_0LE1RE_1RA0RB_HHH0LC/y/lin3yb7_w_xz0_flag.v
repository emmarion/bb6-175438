(* lin3yb7_w_xz0_flag (stage lin3xz0): THE FOUR PREMISES OF lin3yb7_w_yb1_lineF.offF for the flag lin3yb7_w_xz0_deep.carryV (carries up to 15 A = 352 X only).
   rowGapV k m i = lin3yb7_w_xy2_kind.rowRest, row_edge or carry_tied: lin3yb7_w_yb1_line10.rowGapT without carry_over.
   lawV : LawF;  flagV : FlagF;  tiedV : TiedF;  goneV : GoneF.   No level theorem here, no cap, no width, no step bound. *)
From Coq Require Import Arith ZArith Bool Lia.
From L3 Require Import lin3e221_loop.
From L3 Require lin3yb7_w_xy2_kind lin3yb1_kind lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_ckind lin3yb1_date lin3yb7_w_yb1_line9 lin3e227_upper lin3e9_unit lin3yb7_w_xz0_deep lin3yb7_w_xz0_top.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation carryV := lin3yb7_w_xz0_deep.carryV.
Definition rowGapV (k m i:nat) : Prop := lin3yb7_w_xy2_kind.rowRest k m i \/ lin3yb1_kind.row_edge k m i \/ lin3yb7_w_yb1_ckind.carry_tied k m i.
Theorem lawV n m b i : 9<=level n -> i+5<=level n -> ~rowGapV (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K9 _ NG Gn Lt.
 assert (Dc:{row_carry (level n) m i}+{~row_carry (level n) m i}).
 { unfold lin3yb1_kind.row_carry. destruct (lt_dec (lU (level n) m i) (lM (level n) m i)) as [A|A];[|right;tauto].
   destruct (Z_le_dec (lin3yb1_date.lP (level n) i (lU (level n) m i)) (lin3e9_unit.AP (lin3yb1_date.lSz (level n) i))) as [B|B];[|right;tauto].
   destruct (Nat.eq_dec (lin3yb1_date.sl (lU (level n) m i)) 3) as [C|C];[left;tauto|right;tauto]. }
 destruct Dc as [Rc|Nc].
 - apply lin3yb7_w_xz0_top.carry_all;[lia|exact Rc|intro E;apply NG;right;left;exact E].
 - rewrite (lin3yb7_w_xz0_top.carryV_same _ _ _ Nc). apply lin3yb7_w_yb1_line9.lawS;[|exact Gn|exact Lt].
   intros [G|[G|[G|[G|G]]]];[apply NG;left;exact G|apply NG;right;left;exact G|exact (Nc (proj1 G))|exact (Nc (proj1 G))|exact (Nc (proj1 G))].
Qed.
Theorem flagV k m i : carryV k m i=true -> row_carry k m i. Proof. intro C. exact (proj1 (lin3yb7_w_xz0_top.carryV_row k m i C)). Qed.
Theorem tiedV k m i : carryV k m i=true -> lU k m (S i)=lM k m (S i) -> rowGapV k m i.
Proof. intros C E. do 2 right. exact (conj (flagV k m i C) E). Qed.
Theorem goneV k m i : carryV k m i=true -> lin3yb7_w_yb1_kind9.goneAt k m (S i) -> rowGapV k m (S i).
Proof.
 intros C (Ms & Ev & Lo & Sp). apply lin3yb7_w_xz0_deep.carryV_L in C. left. split;[exact Ms|]. do 2 right. split;[exact Ev|]. split;[exact Lo|right]. split;[|exact Sp].
 exists i. split;[reflexivity|]. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C _]. exact C.
Qed.
