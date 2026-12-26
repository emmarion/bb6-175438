From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk lin3b1_jump lin3t_round lin3e605_rear lin3e605_split lin3e476_step lin3e96_ind lin3e402_gate lin3e402_finish lin3e402_band lin3e610_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e620_drop lin3e620_ceil.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma marker_limits y t l B dst : 10<=y -> (0<=t<=3*p4 y)%Z ->
 (Z.of_nat (B+10)<=p4 y)%Z -> outcome false y t l B dst ->
 exists v,dst=frozen y l (S v) /\ 1<=v /\ (p4 (S y)<=Z.of_nat v<=128*p4 y)%Z.
Proof.
 intros H T D (X & E & Pay). unfold evenEnd in Pay.
 change (tlen tE) with 0 in Pay.
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as L. rewrite <-p4_eq in L.
 destruct X as [|v];[lia|]. exists v. split;[exact E|]. rewrite fourS. lia.
Qed.
Lemma capped_marker u q e b src l a G :
 let p:=farSize false u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> 2<=u -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>1 ->
 fundedDrop q e b (right_at false u) src l a G ->
 exists v, src -[tm]->+ frozen y l (S v) /\ 1<=v /\
 (p4 (S y)<=Z.of_nat v<=128*p4 y)%Z.
Proof.
 intros p z y Scale U Size Top M (j & Cap & Mid & Before).
 change (right_at false u) with (farS (FarO u)) in Before.
 replace (FarO u) with (FarO (S (S p))) in Before by (unfold p,farSize;f_equal;lia).
 destruct (costed q e p _ b _ l src Scale Size Top Mid Before) as (dst & Path & Out).
 unfold paid_out in Out. cbv zeta in Out. fold z y in Out.
 rewrite (proj2 (Nat.eqb_neq _ _) M) in Out.
 pose proof (tail_top z p _ (proj1 Size) (cross_top _ _ _ b Scale Mid)
   ltac:(rewrite crossed_residue;exact M)) as T.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E.
 pose proof (proj1 (train_band _ _ _ (proj1 Size) E)) as L.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D.
 fold z y in D. pose proof (four_pos p). pose proof (four_pos y).
 destruct (marker_limits y _ _ _ _ ltac:(unfold y;destruct Size;lia)
   (conj (Z.le_trans _ _ _ (Z.mul_nonneg_nonneg 4 _ ltac:(lia) (Z.lt_le_incl _ _ (four_pos p))) L) T) D Out)
   as (v & -> & Result).
 exists v. exact (conj Path Result).
Qed.
