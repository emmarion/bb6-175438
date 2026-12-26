From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e368_origin lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3h05_origin lin3h12_route lin3h14_open lin3h15_base lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h42_rect lin3h50_lift lin3h52_chain lin3h53_stack lin3h61_kind lin3h67_far lin3i32_exit lin3r_rules lin3x03_u_h52_chain lin3x06_base lin3x06_w_i27_life.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3h12_route lin3h15_base lin3e41_tow lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e223_place lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h22_values lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h42_rect lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h50_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Open Scope nat_scope.
Local Notation farK := lin3h61_kind.farK.
From L3 Require Import lin3i32_exit.
Local Open Scope nat_scope.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem root_runK FbN sk pk q (fn:nat->Z) u D (a:bool) (p y:nat) z w (mid:Q*tape) :
 7<=ka<=26 -> roomAtO true n (2*D+3+4*q-1) -> 2<=D -> RLk ka (2*(D+2*q)+3) -> readyK ka D ->
 (forall i, i<q -> fn (u+i)=@lin3h52_chain.amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z a p y w ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists dst, mid -[tm]->* dst /\ farK n FbN sk pk (2*(D+2*q)+3) (rowK ka (D+2*q) w) dst /\ readyK ka (D+2*q).
Proof.
 intros K7 Room D2 L Y E T FK.
 assert (Sp:forall i, i<q -> ka+7<=@lin3h16_e511_scale.spanT true (D+2*i)).
 { intros i Hi. unfold lin3h16_e511_scale.spanT. change (@lineOg true) with 1. lia. }
 destruct (@lin3x03_u_h52_chain.root_chainD true ka q D u fn a p y z a p y w ltac:(lia) (lin3x06_base.mature_origin ka ltac:(lia))
   D2 Sp L Y E T) as (A & Y2).
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) A)) as B.
 destruct (lin3h61_kind.near_kind n FbN sk pk (2*D+3) (4*q) true 0 _ true _ mid
   ltac:(change (lin3e368_origin.origin true) with 1;lia) Room B FK) as (dst & Run & FK2).
 exists dst. split;[exact Run|]. replace (2*D+3+4*q) with (2*(D+2*q)+3) in FK2 by lia.
 exact (conj FK2 Y2).
Qed.
Theorem tower_runK FbN sk pk h q z t v (a:bool) (p y:nat) (mid:Q*tape) :
 let D:=2*S (thirdDate h)+2 in
 7<=ka<=26 -> roomAtO true n (2*D+3+16*q-1) -> RLk ka (2*(D+8*q)+3) -> readyK ka D ->
 dP d2=Pnx (upperP ka) -> rowRect d2 W (amF ka) U K -> 8+4*(h+q)<=U -> 4+2*(h+q)<=K ->
 overRow d2 (amK ka) h z t ->
 routeActionsD (Pnx (dP d2)) (childClock d2 (amK ka)) h q a p y t a p y v ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists w dst, mid -[tm]->* dst /\ farK n FbN sk pk (2*(D+8*q)+3) (rowK ka (D+8*q) w) dst /\
  overRow d2 (amK ka) (h+q) w v /\ readyK ka (D+8*q).
Proof.
 intros D K7 Room L Y EP R HU HK O T FK.
 assert (RA:RegA (dP d2)) by exact (proj1 (proj2 R)).
 destruct (lin3h50_lift.route_chainD d2 (amK ka) h q z t a p y a p y v RA
   (lin3h53_stack.rect_paidN d2 W (amF ka) U K (h+q) R ltac:(lia) ltac:(lia)) O T) as (w & A & O').
 rewrite EP in A.
 assert (E:forall i, i<4*q -> rowIn d2 (amK ka) (thirdDate h+i)=@lin3h52_chain.amtD true ka (D+2*i)).
 { intros i Hi. rewrite (two_amount ka d2 W U K (thirdDate h+i) R ltac:(unfold thirdDate;lia)).
   f_equal. unfold D,thirdDate. lia. }
 destruct (root_runK FbN sk pk (4*q) (rowIn d2 (amK ka)) (thirdDate h) D a p y z w mid K7
   ltac:(replace (2*D+3+4*(4*q)-1) with (2*D+3+16*q-1) by lia;exact Room) ltac:(unfold D;lia)
   ltac:(replace (2*(D+2*(4*q))+3) with (2*(D+8*q)+3) by lia;exact L) Y E A FK) as (dst & Run & FK2 & Y2).
 replace (D+2*(4*q)) with (D+8*q) in FK2,Y2 by lia.
 exists w,dst. exact (conj Run (conj FK2 (conj O' Y2))).
Qed.
Theorem irr_stackK FbN sk pk (l:rowsT) P0 f0 u0 h q z y0 t v (a:bool) (p y:nat) (mid:Q*tape) :
 let N:=cnt l q in let D:=2*S (thirdDate h)+2 in
 lin3x06_w_i27_life.lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 q ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 routeActionsD P0 f0 u0 q a p y t a p y v ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists w y1 (dst:Q*tape), mid -[tm]->* dst /\
  farK n FbN sk pk (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l q) y1 v /\ readyK ka (D+8*N).
Proof.
 intros N D (K7 & Yg & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein T FK.
 destruct (stack_chainD l P0 f0 u0 q y0 t a p y a p y v Lk St T) as (y1 & A & St1).
 rewrite EP in A. fold N in A.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) N _ h _ _ _ _ _ _ _ _ Ein A) as A'.
 destruct (tower_runK FbN sk pk h N z y0 y1 a p y mid K7 ltac:(apply Room;lia) Lim Y EP2 R
   ltac:(lia) ltac:(lia) O A' FK) as (w & dst & Run & FK2 & O2 & Y2).
 exists w,y1,dst. exact (conj Run (conj FK2 (conj O2 (conj St1 Y2)))).
Qed.
End Kind.
