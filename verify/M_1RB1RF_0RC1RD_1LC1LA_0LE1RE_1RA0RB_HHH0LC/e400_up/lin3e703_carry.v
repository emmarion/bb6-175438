From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e35_kap lin3e212_merge lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e702_merge.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma input_equations ka i j rho m :
 paidLow ka i j rho m -> psi (evenF (sizeM ka)) rho=psiIn ka i j.
Proof.
 intros (J & D & _).
 assert (A:(rho<=maxSN (evenF (sizeM ka)))%N)
    by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 pose proof (used_psi (evenF (sizeM ka)) rho rho (or_introl eq_refl) A (N.le_refl _)) as P.
 rewrite N.sub_diag in P. unfold demand,billM,lin3e212_merge.debit,psiIn,evenF,sizeM in *. lia.
Qed.
Theorem child_equations ka i j w rho m :
 (3<=ka)%nat -> (4100<=w)%nat -> paidLow ka i j rho m -> childOK ka i j w ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H (A & B & V) P. pose proof (input_equations _ _ _ _ _ H) as U.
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
Lemma value_equations ka i j w rho m ct s inc :
 (4100<=w)%nat -> paidLow ka i j rho m ->
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct=Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 (s<=2*LpN (above ka))%N ->
 childNumbers ka i j w s (inc+m).
Proof.
 intros W M P C Y.
 pose proof (input_equations _ _ _ _ _ M) as U.
 unfold evenF in U. rewrite (proj1 (width_eq ka)) in U. fold P in U.
 destruct M as (_ & _ & G).
 destruct (e20_carry_value P rho _ ct (above ka) s 4 inc _ C Y) as (X & L).
 rewrite U in X.
 assert (E:Z.of_N (N.of_nat (w-4))=Z.of_nat w-4) by lia.
 rewrite E in X,L.
 split;[exact Y|]. split.
 - unfold childPsi15,CD. fold (childWidth ka). fold P.
   change (Z.of_nat 4) with 4 in X. rewrite X. ring.
 - rewrite cellsFN_O. rewrite psiE_cells in U.
   unfold childMass3. fold P.
   change (Z.of_nat 4) with 4 in L. lia.
Qed.
Theorem carry_equations ka i j w rho m g l Xs r :
 (3<=ka)%nat -> (4100<=w)%nat -> paidLow ka i j rho m ->
 childOK ka i j w -> ccUK ka<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n, childNumbers ka i j w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G.
 destruct (child_equations _ _ _ _ _ _ K W M A) as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ K);destruct A as (H & _);lia|].
 exists s,(inc+m)%N. split.
 - exact (value_equations _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
