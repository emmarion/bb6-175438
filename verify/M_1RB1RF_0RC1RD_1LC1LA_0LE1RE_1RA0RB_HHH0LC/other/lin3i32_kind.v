From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e281_clear lin3e368_origin lin3e41_tow lin3e42_fast lin3e512_turn lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e582_path lin3e626_direct lin3e626_kind lin3h05_origin lin3h12_route lin3h14_open lin3h15_base lin3h15_e505_step lin3h15_line lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h42_rect lin3h50_lift lin3h52_chain lin3h53_stack lin3h61_kind lin3h67_far lin3i27_life lin3i32_exit lin3i32_root lin3i32_tok lin3r_rules.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3h12_route lin3e582_path lin3e512_turn lin3h15_base lin3h15_line lin3h15_e505_step lin3e41_tow lin3e281_clear lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e223_place lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h22_values lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h42_rect lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h50_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack lin3i27_life.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
From L3 Require Import lin3i32_tok.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation farK := lin3h61_kind.farK.
From L3 Require Import lin3i32_exit.
Local Open Scope nat_scope.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem root_runK FbN sk pk q (fn:nat->Z) u D (a:bool) (p y:nat) z w (mid:Q*tape) :
 7<=ka<=17 -> roomAtO true n (2*D+3+4*q-1) -> 2<=D -> RLk ka (2*(D+2*q)+3) -> readyK ka D ->
 (forall i, i<q -> fn (u+i)=@lin3h52_chain.amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z a p y w ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists dst, mid -[tm]->* dst /\ farK n FbN sk pk (2*(D+2*q)+3) (rowK ka (D+2*q) w) dst /\ readyK ka (D+2*q).
Proof.
 intros K7 Room D2 L Y E T FK.
 assert (Sp:forall i, i<q -> ka+7<=@lin3h16_e511_scale.spanT true (D+2*i)).
 { intros i Hi. unfold lin3h16_e511_scale.spanT. change (@lineOg true) with 1. lia. }
 destruct (@lin3h52_chain.root_chainD true ka q D u fn a p y z a p y w ltac:(lia) (mature_origin ka ltac:(lia))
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
 7<=ka<=17 -> roomAtO true n (2*D+3+16*q-1) -> RLk ka (2*(D+8*q)+3) -> readyK ka D ->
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
 lineOK n d2 W U K h N -> readyK ka D ->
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
Theorem irr_exitK FbN sk pk (l:rowsT) P0 f0 u0 h z y0 t wf Pc (mid:Q*tape) :
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in let q:=S (Pnx Pc) in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 1 ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 exitTok P0 (f0 u0) q t wf -> RegA Pc -> directGuard sk pk q ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists rho (a:BinNums.N) w y1 (dst:Q*tape), (2<=a)%N /\ payBand pk q (N.to_nat (a-2)) /\ mid -[tm]->+ dst /\
  farK n FbN (nextKind sk rho) (nextSize sk pk q rho) (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (wf a) /\ readyK ka (D+8*N).
Proof.
 intros N D q (K7 & Yg & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein V RAc DG FK.
 assert (K6:6<=ka) by lia.
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 destruct (tok_stack l true 0 0 P0 f0 u0 q y0 t wf Lk St V) as (s1 & wf1 & A4 & V4 & St4).
 pose proof (cnt_pos l 1 (le_n _)) as C1. fold N in C1,A4,V4.
 set (c1n:=N-1) in *. assert (Ec:N=S c1n) by (unfold c1n;lia). clearbody c1n.
 rewrite EP in A4,V4.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h _ _ _ _ _ _ _ _
   (fun i Hi=>Ein i ltac:(lia)) A4) as A4'.
 rewrite (Ein c1n ltac:(lia)) in V4.
 destruct (tower_runK FbN sk pk h c1n z y0 s1 true 0 0 mid K7
   ltac:(apply Room;unfold D,thirdDate;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia)
   Y EP2 R ltac:(lia) ltac:(lia) O A4' FK) as (w2 & c2 & Run2 & FK2 & O2 & Rd2).
 set (h4:=h+c1n) in *.
 assert (ED4:2*S (thirdDate h)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;lia).
 rewrite ED4 in FK2,Rd2.
 destruct (tok_one d2 (amK ka) h4 w2 s1 q wf1 true 0 0 RA2
   (lin3h53_stack.rect_paidN d2 W (amF ka) U K (S h4) R ltac:(unfold h4;lia) ltac:(unfold h4;lia))
   O2 V4) as (s2 & wf2 & A5 & V5 & O5).
 rewrite EP2 in A5,V5.
 set (D4:=2*S (thirdDate h4)+2) in *.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK ka) (thirdDate h4+i)=@lin3h52_chain.amtD true ka (D4+2*i)).
 { intros i Hi. rewrite (two_amount ka d2 W U K (thirdDate h4+i) R ltac:(unfold thirdDate,h4;lia)).
   f_equal. unfold D4,thirdDate. lia. }
 destruct (root_runK FbN sk pk 3 (rowIn d2 (amK ka)) (thirdDate h4) D4 true 0 0 w2 s2 c2 K7
   ltac:(apply Room;unfold D4,thirdDate,h4;lia) ltac:(unfold D4;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D4,thirdDate,h4;lia)
   Rd2 (fun i Hi=>Eamt i ltac:(lia)) A5 FK2) as (c3 & Run3 & FK3 & Rd3).
 set (D5:=D4+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3i32_root.tok_root true ka D5 _ q s2 wf2 ltac:(lia) (mature_origin ka ltac:(lia))
   ltac:(unfold lin3h16_e511_scale.spanT;change (@lineOg true) with 1;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D5,D4,thirdDate,h4;lia)
   Rd3 V5) as (V6 & Bl & Rd6).
 destruct V6 as (d & ds & row & ss & Ed & Sh & Ej & Ez & Ew).
 rewrite (@lin3h52_chain.rowD_eq true) in FK3. rewrite Ez in FK3.
 rewrite (lin3h52_chain.due_lineT ka) in Sh,Ew.
 set (Q5:=2*D5+3) in *.
 assert (Sh':shortPath d ds row ss (balanceAt ka (17+8*Q5) (2+2*Q5))) by exact Sh.
 assert (Ew':forall a, zoneT (d::ds) (cleared (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)) a) []=
   @lin3h15_e505_step.line true ka (2*(D5+2)) (startRow (D5+2) (@lin3h17_e512_turn.refund true ka D5)) (wf2 a))
   by (intro a;symmetry;exact (Ew a)).
 pose proof (lin3h61_kind.exit_kind n FbN Q5 d ds row ss c3 sk pk Pc) as XK.
 cbv zeta in XK. rewrite Ej in XK.
 destruct (XK Ed RAc eq_refl DG ltac:(intros _;unfold Q5;lia)
   ltac:(apply Room;unfold Q5,D5,D4,thirdDate,h4;lia) Sh' FK3) as (a & c4 & A2 & PB & Run4 & FK4).
 rewrite (Ew' a) in FK4. replace (S Q5) with (2*(D5+2)) in FK4 by (unfold Q5;lia).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN _ _ (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;lia)
   ltac:(apply Room;unfold D5,D4,thirdDate,h4;lia) B3' FK4) as (c5 & Run5 & FK5).
 assert (EDf:D+8*N=D5+2) by (unfold D,D5,D4,thirdDate,h4;lia).
 assert (Ehf:h+N=S h4) by (unfold h4;lia).
 eexists. exists a,(wf2 a),(wf1 a),c5. split;[exact A2|]. split;[exact PB|]. split.
 { apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run2 Run3)).
   exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 rewrite EDf. split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by lia.
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by lia. replace (2*(D5+2)+3) with (2*D5+7) by lia. exact FK5. }
 split;[rewrite Ehf;exact (O5 a)|]. split;[exact (St4 a)|].
 replace (D5+2-2) with D5 by lia. exact Rd6.
Qed.
End Kind.
