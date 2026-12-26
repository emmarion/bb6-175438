From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e35_kap lin3e213_pair lin3e37_lean lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e222_guard lin3e222_child lin3e222_values lin3e492_prove lin3e492_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem build_wide ka i j w rho m d :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m -> let Y:=childTest ka i j w in
 0<=Y -> 2*Y<=m5K ka ->
 winC (2*S (PK ka)+2) (ka+4) (ka+d) 0
     (Z.to_N Y mod 4^N.of_nat (S (ka+d)))=true ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H y A B V P. unfold y in *. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ (ka+4) (ka+d) 0 (debB_cK ka K)).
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
Theorem cycle_ascent ka w rho m g l Xs r :
 (6<=ka)%nat -> (4100<=w)%nat -> paidM ka 18 5 rho m ->
 Z.of_nat w=cycleGap ka 12 3 -> ccUK ka<=Z.of_nat g ->
 0<signedM ka 18 5 w /\
 exists s n, childNumbers ka 18 5 w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G. assert (H:(3<=ka)%nat) by lia.
 destruct (cycle_bounds ka 12 3 w K ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia) A) as [L U].
 destruct (build_wide ka 18 5 w rho m 6 H W M L U (next_child_window ka w K A L))
   as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ H);change (0<=childTest ka 18 5 w) in L;lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
