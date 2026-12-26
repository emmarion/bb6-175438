From L3 Require lin3e267_class lin3e270_complete lin3e270_range lin3e40_x lin3e41_tow lin3e42_fast lin3e570_row lin3e573_land lin3e579_age lin3e579_class lin3e579_tower lin3e581_paid lin3e581_range lin3e584_row lin3e592_base lin3e644_transfer lin3e644_width lin3e645_bill lin3e645_wide.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_class lin3e270_complete lin3e270_range lin3e40_x lin3e41_tow lin3e581_range lin3e584_row lin3e42_fast lin3e570_row lin3e573_land lin3e579_age lin3e592_base lin3e579_class lin3e579_tower lin3e644_width lin3e644_transfer lin3e581_paid.
Import ListNotations.
From L3 Require Import lin3e645_wide lin3e645_bill.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.capital rowPrice.
Theorem profiles k z :
 7<=k -> z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K Z0. destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 split.
 - destruct z as [|z];[rewrite profile_zero;apply fifth_ok;lia|].
   unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
 - split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
   unfold profile. apply generated_class;lia.
Qed.
Lemma late_scan k z r a u :
 7<=k -> z<=k -> provision k z r a -> k<lock z u -> alignedScan (profile k z) r u.
Proof.
 intros K Z0 (_ & W & _) T. destruct (profiles k z K Z0) as (D & R & C).
 apply (proj2 (youngest _ _ _ D C)).
 exact (div_width (S (rowIndex z)) _ (u-u/2) (span k (rowIndex z)) W
   ltac:(pose proof (lock_width _ _ _ _ T (le_n u));unfold childH in *;lia)).
Qed.
Theorem late_gate k z r a u :
 let d:=profile k z in
 7<=k -> z<=k -> provision k z r a -> k<lock z u ->
 (forall v,S u<=v<=u+3 -> rowFund d r v) ->
 lin3e581_paid.accepts (dP d) (hitAt d r u).
Proof.
 intros d K Z0 (U & W & _) T F.
 destruct (profiles k z K Z0) as (D & R & C). fold d in D,R,C.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 U))))) as A.
 pose proof (row_hit d r u R A F) as X.
 set (i:=rowIndex z). exists (childH k i),(childH k i),0.
 destruct (all_width k z K Z0) as [J B].
 exact (wide_hit k i (rowClass z) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
   J B D (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia)) (proj1 X) W (lock_width k z u (S u) T ltac:(lia))).
Qed.
