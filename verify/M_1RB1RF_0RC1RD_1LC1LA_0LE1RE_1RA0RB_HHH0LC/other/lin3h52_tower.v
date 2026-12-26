From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e93_sweep lin3h05_origin lin3h09_side lin3h12_route lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h42_rect lin3h50_bridge lin3h50_lift lin3h52_chain lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h17_e512_turn lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h17_e546_gate lin3h18_cycle lin3h52_chain.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation amt ka := (fun u=>@lin3h22_values.amountAt true ka u).
Lemma amt_call ka u : @amtD true ka (2*S u+2)=@lin3h22_values.amountAt true ka u.
Proof.
 rewrite (@amtD_eq true). unfold lin3h22_values.amountAt.
 replace (2*S u+2-2) with (2*u+2) by lia. reflexivity.
Qed.
Theorem tower_runG n FbN tail (d:ldat) W U K h q z t a p y b e g v (mid:Q*tape) :
 let ka:=level n in let r:=@lin3h22_values.amountAt true ka 0 in let D:=2*S (thirdDate h)+2 in
 7<=ka<=17 -> first_dateO true ka=0 -> (0<q -> roomAtO true n (2*D+3+4*(4*q)-1)) ->
 @rootLimit true ka (2*(D+8*q)+3) -> @lin3h18_cycle.rowReady true ka D (@refund true ka (D-2)) ->
 dP d=Pnx (upperP ka) -> lin3h42_rect.rowRect d W (amt ka) U K -> 8+4*(h+q)<=U -> 4+2*(h+q)<=K ->
 overRow d r h z t ->
 routeActionsD (Pnx (dP d)) (childClock d r) h q a p y t b e g v ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists w (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN b e g tail (2*(D+8*q)+3) (@rowD true ka (D+8*q) w) dst /\
  overRow d r (h+q) w v /\
  @lin3h18_cycle.rowReady true ka (D+8*q) (@refund true ka (D+8*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka r D K7 Yg Room L Y EP R HU HK O T Res Far.
 assert (RA:RegA (dP d)) by exact (proj1 (proj2 R)).
 destruct (lin3h50_lift.route_chainD d r h q z t a p y b e g v RA
   (fun i Hi=>lin3h50_bridge.rect_paid d W (amt ka) U K R i ltac:(lia) ltac:(lia)) O T) as (w & A & O').
 rewrite EP in A.
 assert (E:forall i, i<4*q -> rowIn d r (thirdDate h+i)=@amtD true ka (D+2*i)).
 { intros i Hi. unfold D. replace (2*S (thirdDate h)+2+2*i) with (2*S (thirdDate h+i)+2) by lia.
   rewrite amt_call. symmetry.
   exact (lin3h50_bridge.rect_input d W (amt ka) U K R (thirdDate h+i) ltac:(unfold lin3e565_seed.thirdDate;lia)). }
 destruct (root_runG n FbN tail (4*q) (rowIn d r) (thirdDate h) D a p y z b e g w mid K7 Yg
   ltac:(intro Hq;apply Room;lia) ltac:(lia)
   ltac:(replace (2*(D+2*(4*q))+3) with (2*(D+8*q)+3) by lia;exact L) Y E A Res Far) as (dst & Run & Far2 & Y2 & Lo & Hi).
 replace (D+2*(4*q)) with (D+8*q) in Far2,Y2 by lia.
 exists w,dst. exact (conj Run (conj Far2 (conj O' (conj Y2 (conj Lo Hi))))).
Qed.
