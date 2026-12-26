From L3 Require lin3e227_upper lin3e318_three lin3e579_class lin3e579_speed lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3i37_row lin3i38_kept lin3w09_cut lin3w09_lean lin3x17_row.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row.
Import ListNotations.
From L3 Require Import lin3e695_drop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rapid := lin3e318_three.rapid.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation leanRoute := lin3w09_lean.leanRoute.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation X4 P := (4^Z.of_nat P)%Z.
Lemma ck_paidL P g d r W x U K l h h1 m mA i q ws :
 lin3x17_row.rowRect d W x U K -> x 0%nat=r -> P=dP d -> (forall v, v<mA -> g v=rowIn d r v) ->
 cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
 q<=3 -> 8+4*h1+q<=U -> 5+2*h1<=K ->
 dlam d=lamT i -> rapid d -> linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*((thirdDate h1+q)-(thirdDate h1+q)/2) -> (tollL (dP d)<=rowPrice d r (thirdDate h1+q))%Z ->
 thirdDate h1+q<m -> m<=mA ->
 cutsL P g ((d,r)::l) h m mA ((d,r,thirdDate h1+q,m,lin3i38_kept.cutFields d r h1 q)::ws).
Proof.
 intros R E EP Eg C Hq HU HK L Ra Li Co Age T Hu Hm. subst r.
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x U K R) as V.
 pose proof (lin3i37_row.marked_age d (x 0%nat) _ i (proj1 V) Co L Age) as M.
 destruct (lin3i37_row.turn_atoms d (x 0%nat) _ i V Ra L Li M T) as (F & Fo & Du & _).
 apply (lin3w09_cut.cl_cons P g d (x 0%nat) l h h1 m mA i q ws EP Eg (proj1 (proj2 R)));
  [|exact C|exact Hq| |exact V|exact L|exact Ra|exact Li|exact Du|exact Hu|exact Hm|exact F|exact Fo|exact M].
 - apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W x U K R j);clear - Hj HU HK;lia.
 - intros v Hv. apply (lin3ex6u_c_h50_bridge.rect_fund d W x U K R v);[unfold thirdDate in Hv;clear - Hv HU Hq;lia|].
   unfold thirdDate in Hv. assert (Hv':v<=4*h1+11) by (clear - Hv Hq;lia).
   apply (Nat.le_trans _ ((4*h1+11)/2));[apply Nat.Div0.div_le_mono;exact Hv'|].
   replace (4*h1+11) with (1+(2*h1+5)*2) by (clear;lia). rewrite Nat.div_add by (clear;lia).
   change (1/2) with 0. clear - HK. lia.
Qed.
