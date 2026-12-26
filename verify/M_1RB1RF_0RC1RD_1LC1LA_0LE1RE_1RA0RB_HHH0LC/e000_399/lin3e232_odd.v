From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e191_boundary lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e212_edge lin3e16_turn lin3e230_enter.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shortOdd q s G := (psi (FO q tE) s-Z.of_N G-psi (FO q tE) 0)%Z.
Definition oddHit q j h D :=
 let F:=FO q t1 in
 (0<D)%Z /\ (1<=j<=maxSN F)%N /\ h<=3 /\ (N.of_nat h<usedFN F j 1)%N /\
 (Z.of_N (usedFN F j j)-Z.of_nat h=D)%Z.
Theorem stop_odd p s m G :
 let q:=S p in let F:=FO q t1 in let U:=offset F s (N.to_nat G) in
 (s<=2*LpN q)%N -> (Z.of_N G<psi (FO q tE) s)%Z ->
 let j:=stopAt F U in let h:=remGap F U in let B:=mass F s (N.to_nat m) (N.to_nat G) in
 oddHit q j h (shortOdd q s G) /\
 forall l r, upAt p l s m G r -[tm]->* scene F j l (B-(cellsFN F j+h)) h r.
Proof.
 intros q F U S0a L j h B.
 assert (T:(s<=maxSN F)%N) by exact S0a.
 assert (K:famOK F) by (right;reflexivity).
 assert (P:(0<shortOdd q s G)%Z).
 { unfold shortOdd. assert (N0:(psi (FO q tE) 0<=0)%Z) by (unfold psi;lia). lia. }
 assert (M:(U<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) T). unfold U,offset. lia. }
 destruct (exact_stop F U K M) as (A & J & W).
 change (cutoff F j h U) in A. change (j=0 \/ (1<=j /\ N.of_nat h<usedFN F j 1))%N in W.
 change (Z.of_N (usedFN F j j)-Z.of_nat h=deficit F U)%Z in J.
 assert (D:deficit F U=shortOdd q s G).
 { unfold deficit,U,offset,F,shortOdd. rewrite !psi_t1. lia. }
 rewrite D in J.
 destruct W as [E|[W Y]].
 - rewrite E in J. unfold usedFN in J.
   rewrite N.sub_0_r in J. lia.
 - pose proof (proj1 A) as R. pose proof (single_limit F j K (conj W R)).
   assert (Small:h<=3) by lia. split;[exact (conj P (conj (conj W R) (conj Small (conj Y J))))|].
   intros l r. unfold upAt. rewrite lin3d31_orbit.phiO_N.
   exact (lin3e191_boundary.land F j h U s (N.to_nat m) (N.to_nat G) l r B K A T eq_refl eq_refl).
Qed.
