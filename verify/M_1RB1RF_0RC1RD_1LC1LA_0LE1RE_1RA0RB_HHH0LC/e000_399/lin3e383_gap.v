From L3 Require lin3e223_place lin3e230_cost lin3e236_deposit lin3e236_fresh lin3e237_cycle lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e245_last lin3e246_frozen lin3e251_deposit lin3e251_loaded lin3e251_offer lin3e38_up lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e38_up lin3e230_cost lin3e42_fast lin3e236_fresh lin3e236_deposit lin3e237_cycle lin3e244_cap lin3e244_move lin3e243_affine lin3e243_range lin3e245_last lin3e246_frozen lin3e251_loaded lin3e251_deposit lin3e251_offer lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque front3 lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi newLv lin3e238_cross.topSix thirdGap.
Lemma placed_ceiling ka r u rs y p d b h :
 let z:=fill3 ka r u rs y in
 3<=ka -> series3 ka r p -> length rs+u+2<=p ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 issued4 ka d z b h ->
 (Z.of_nat h<=Z.of_nat y+32*p4 (front3 ka))%Z.
Proof.
 intros z K F Size Al (g & gf & rho & m & s & inc & Eq & M & _ & Bill).
 set (st:=freshL rs y) in *.
 set (a:=shift3 ka u r) in *.
 pose proof (series_cap ka r p u rs F ltac:(lia)) as C.
 pose proof (proj2 (proj2 (proj1 (front_last ka a st K Al C)))) as A.
 set (st':=start3 ka r u rs y).
 pose proof (proj1 (next_zone ka r p u st K F ltac:(lia)
    ltac:(change (length rs+u<=p);lia) Al I)) as Next.
 change (aligned3 ka (shift3 ka (S u) r) st') in Next.
 pose proof (start3_length ka r u rs y) as Len. fold st' in Len.
 pose proof (series_cap ka r p (S u) (rsOf st') F ltac:(lia)) as Cap.
 pose proof (proj1 (proj2 (proj1 (front_last ka _ st' K Next Cap)))) as B.
 pose proof (frozen_upper3 ka y _ _ K A B) as Upper.
 assert (E:lin3e237_cycle.backGap z=gf) by (rewrite Eq;reflexivity).
 rewrite <-E in Bill.
 change (thirdGap (front3 ka) (lin3e237_cycle.backGap z)<=Z.of_nat y+32*p4 (front3 ka))%Z in Upper.
 assert (U:(0<=upperCost (front4 ka) s)%Z).
 { pose proof (proj1 (expense_limit (front4 ka) s (proj1 (regA_PL ka 3 K)) (proj1 (proj1 M)))).
   unfold upperCost. lia. }
 clear - U Bill Upper. lia.
Qed.
