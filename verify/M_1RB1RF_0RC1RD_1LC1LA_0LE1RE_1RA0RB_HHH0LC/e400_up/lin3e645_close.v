From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_row lin3e591_orbit lin3e570_row lin3e587_inside lin3e644_row lin3e644_transfer lin3e644_coeff lin3e644_drive lin3e645_wide lin3e645_align lin3e592_limit lin3e592_base lin3e642_pay.
Import ListNotations.
From L3 Require Import lin3e645_use lin3e592_gain lin3e591_adjust.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowFund rowFacts markCert childCert.
Definition earlyCases :=
 forall f:nat->Z,(forall z,coeff z (f z)) ->
 forall k z u,2<=z -> lock z u<=k ->
 (forall j,j<=u/2 -> markCert f k z u j) /\ childCert f k z u.
Lemma with_coeff z A :
 coeff z A -> exists f:nat->Z, (forall i,coeff i (f i)) /\ f z=A.
Proof.
 intro V. exists (fun i=>if Nat.eq_dec i z then A else adjustment i).
 split;[intro i;destruct (Nat.eq_dec i z) as [->|N];[exact V|]|destruct (Nat.eq_dec z z);congruence].
 split;[split;[exact (proj1 (square_adjustment i))|apply Z.le_refl]|].
 exact (conj (adjustment_fifteen i) (start_div i)).
Qed.
Lemma all_scans k z a r A :
 earlyCases -> 2<=z -> k=z+a+6 -> rowFacts k z r a A ->
 forall u,u<visits_left a -> rowFund (profile k z) r u.
Proof.
 intros Test Z0 K H u U.
 destruct (le_dec (lock z u) k) as [L|L].
 2:{ exact (aligned_fund k z u r a ltac:(lia) ltac:(lia) (proj1 H) U ltac:(lia)). }
 destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & T). subst A.
 pose proof (base_room z u). assert (J:60<=k) by lia.
 destruct (all_profiles k z ltac:(lia) ltac:(lia)) as (D & R & _).
 unfold visits_left in U.
 pose proof (provision_bounds k z r a ltac:(lia) (proj1 H) D) as W.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 H))))))) as Pos.
 apply (fund_inside _ _ _ u D R Pos W ltac:(lia)).
 pose proof (fun j (I:j<=u/2)=> one_mark f B k r a z u j J ltac:(lia) H I
   (mark_in_range _ _ _ u j D Pos W ltac:(lia) I)
   (proj1 (Test f B k z u Z0 L) j I)) as All.
 split;[intros j I;exact (proj1 (All j I))|exact (proj2 (All _ (le_n _)) eq_refl)].
Qed.
Theorem all_tests k : earlyCases -> depthTests k.
Proof.
 intros Test z a r A Z0 K H.
 pose proof (all_scans k z a r A Test Z0 K H) as F. split;[exact F|].
 intros u U.
 assert (G:forall v,S u<=v<=u+3 -> rowFund (profile k z) r v) by
    (intros v Y;exact (F v ltac:(lia))).
 destruct (le_dec (lock z u) k) as [L|L].
 - destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & T). subst A.
   pose proof (base_room z u).
   exact (one_child f B k r a z u ltac:(lia) ltac:(lia) H G (proj2 (Test f B k z u Z0 L))).
 - exact (aligned_gate k z r a u ltac:(lia) ltac:(lia) (proj1 H) ltac:(lia) G).
Qed.
