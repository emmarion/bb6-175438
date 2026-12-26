From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e35_kap lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e13_turn lin3e9_inv lin3e220_merge lin3m2_ahalf lin3e28_carry lin3e28_cert lin3e38_l1c lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e27_law lin3e36_cyc lin3e222_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition psiIn ka i j := AvK ka*remT ka i j+PEK ka.
Lemma input_value ka i j rho m :
 paidM ka i j rho m -> psi (evenF (sizeM ka)) rho=psiIn ka i j.
Proof.
 intros (J & D & _).
 assert (A:(rho<=maxSN (evenF (sizeM ka)))%N)
    by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 pose proof (used_psi (evenF (sizeM ka)) rho rho (or_introl eq_refl) A (N.le_refl _)) as P.
 rewrite N.sub_diag in P. unfold demand,billM,lin3e212_merge.debit,psiIn,evenF,sizeM in *. lia.
Qed.
Theorem build_child ka i j w rho m :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m -> childOK ka i j w ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H (A & B & V) P. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ (ka+4) (ka+4) 0 (debB_cK ka K)).
 apply (certC_intro _ (sizeM ka) _ _ (childTest ka i j w)).
 - exact X.
 - unfold PK. lia.
 - exact I.
 - lia.
 - unfold evenF in U. rewrite U,Y. unfold childTest,psiIn. lia.
 - exact A.
 - rewrite Y. exact B.
 - rewrite Y. exact V.
Qed.
Definition above ka := (2*childWidth ka+3)%nat.
Definition afterChild ka g := Z.to_nat (Z.of_nat g-ccUK ka).
Definition ascent ka l Xs s n g r :=
 cfgR (ls l (btoks Xs)) (N.to_nat n) (enc (phiON (above ka) s))
   (tc t1 *> [S0]^^(afterChild ka g) *> r).
Lemma gap_child ka z g :
 (3<=ka)%nat -> (S (sizeM ka)<=z)%nat -> p4 z<=Z.of_nat g ->
 ccUK ka<=Z.of_nat g /\ Z.of_nat (afterChild ka g)=Z.of_nat g-ccUK ka /\
 p4 (sizeM ka)<=Z.of_nat (afterChild ka g).
Proof.
 intros K Q G. pose proof (compare_p4 _ _ Q) as E. rewrite fourS in E.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L. rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (ccU_K ka K) as H. fold (childWidth ka) in H.
 pose proof (four_pos (sizeM ka)).
 unfold afterChild. fold (childWidth ka). lia.
Qed.
Lemma climb_child ka rho m w g l Xs r ct s inc :
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 ccUK ka<=Z.of_nat g ->
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s (inc+m)%N g r.
Proof.
 intros P C H.
 pose proof (hu16_K ka) as U.
 assert (B:Z.of_nat (debc P)+U16' (PK ka)<=Z.of_nat g) by exact H.
 assert (Y:Z.of_nat (afterChild ka g)=Z.of_nat g-Z.of_nat (debc P)-U16' (PK ka))
    by (unfold afterChild;fold (childWidth ka);fold P;lia).
 pose proof (childChk_run P rho _ ct _ s 4 inc _ l (btoks Xs) (N.to_nat m)
   (g-debc P) (afterChild ka g) r C
   ltac:(unfold U16' in B,U;fold (childWidth ka) in B,U;fold P in B,U;lia)
   ltac:(unfold U16' in B,U,Y;fold (childWidth ka) in B,U,Y;fold P in B,U,Y;lia)) as R.
 replace (debc P+(g-debc P))%nat with g in R by lia.
 rewrite Nat2N.id in R.
 unfold mergedM,scene,evenF,ascent,above.
 rewrite (proj1 (width_eq ka)),WOv_D7,N2Nat.inj_add. exact R.
Qed.
