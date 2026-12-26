From BusyCoq Require Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e368_opening lin3e374_dates lin3e375_size lin3e238_cross lin3e239_band lin3e239_edge lin3e376_scalar.
Import ListNotations.
From L3 Require Import lin3e377_exit lin3e377_date lin3e377_prices lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition restartMap n y f :=
 let ka:=level n in let irr:=branch n in let p:=middleSize n in
 let '(q,d,total) := contactMap ka (remB ka irr 2 4) 2 y in
 (Z.to_nat (returnedMass irr q p d total), Z.to_nat (remainingFar irr q p d f)).
Definition atTwo n l r v b dst :=
 let e:=shape n in
 (p4 e<=Z.of_nat v /\ 16*p4 e<=Z.of_nat b)%Z /\
 exists R, mk6 *> rearOut (branch n) e b r=den R 0inf /\
 twoClock n l R v dst.
Lemma pair_exact n y g v b :
 let ka:=level n in let irr:=branch n in let p:=middleSize n in
 let q:=even4 ka in let d:=remB ka irr 2 4 in
 let u:=incoming3 ka d 2 in let h:=placedGap ka d 2 y in
 let D:=debt4 ka u h in let B:=mass4 ka u h in
 Z.of_nat v=returnToken irr q p D B ->
 Z.of_nat b=returnFar irr q p D g ->
 restartMap n y (farArg irr p g)=(v,b).
Proof.
 intros ka irr p q d u h D B V F.
 rewrite exact_mass in V. rewrite exact_far in F.
 change ((Z.to_nat (returnedMass irr q p D B),
          Z.to_nat (remainingFar irr q p D (farArg irr p g)))=(v,b)).
 rewrite <-V,<-F,!Nat2Z.id. reflexivity.
Qed.
