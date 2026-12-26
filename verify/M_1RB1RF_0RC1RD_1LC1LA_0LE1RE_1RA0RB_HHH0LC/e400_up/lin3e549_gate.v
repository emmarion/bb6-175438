From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e41_tow lin3e258_forecast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_fee lin3e302_pure lin3e549_weight lin3e549_error lin3e549_field.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nextCall d r q j G :=
 let z:=cycleInput d r (S (S (S (S q)))) (S (S j)) G in
 forecast d (fst z) (snd z).
Definition callMass d r q j G :=
 let l:=dlam d in let k:=dkap d in
 factor (dP d) l*(muL l^Z.of_nat j*(l^Z.of_nat (q-j)*vL l k r))
 +(lamNext l-1)*deviation d (cycleCore d r q j) G.
Local Opaque fromRow toRow factor.
Lemma forecast_cycle d r q j G :
 2<=dlam d -> (j<=q)%nat ->
 nextCall d r q j G=toRow d (nextCore d (cycleCore d r q j)) G.
Proof.
 intros L J.
 pose proof (fields_cycle d r q j G L J) as (_ & _ & _ & Y).
 rewrite <-Y. exact (proj1 (fields_cycle d r (S (S (S (S q)))) (S (S j)) G L ltac:(lia))).
Qed.
Theorem forecast_mass d r q j G :
 (j<=q)%nat -> cycleReady d (cycleCore d r q j) G ->
 upMass d (nextCall d r q j G)=callMass d r q j G.
Proof.
 intros J H. pose proof (proj1 (proj2 (proj1 H))) as L.
 rewrite forecast_cycle,actual_mass by assumption.
 unfold callMass,projected. cbv zeta.
 unfold cycleCore,passAt,inputAt at 1.
 rewrite exit_mass,scaled_mass by assumption. reflexivity.
Qed.
Definition priceTest l C a m := muL l^Z.of_nat m*a<l^Z.of_nat m*C.
