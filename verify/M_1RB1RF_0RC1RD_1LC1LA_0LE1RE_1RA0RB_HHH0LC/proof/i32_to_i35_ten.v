(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e232_to_e493_land e234_to_h08_back e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e261_to_e355_merge e267_to_e581_range e272_to_e317_one e272_to_h69_last e27_to_e38_up e290_to_e549_weight e30_to_e40_chk e343_to_e695_law
 e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final e491_to_e706_join
 e499_to_e512_hit e522_to_e566_weight e536_to_e564_small e558_to_h89_step e570_to_e617_path e583_to_e619_place e586_to_e762_edge e610_to_h07_all
 e630_to_e674_lift e645_to_x17_dig e697_to_h22_four e774_to_xf2_cut e84_to_e714_step e84_to_zq_form ex6_to_h24_blank ex6u_c_i35_to_x03_v_i35_chain
 ex6u_to_i31_tower ex6u_to_xb1_scan h09_to_h50_depth h17_to_h17_e595_range h20_to_h30_restart h23_to_h61_band h32_to_x21_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3i32_birth.
Import lin3e20_zone lin3e297_threshold lin3e41_tow lin3e42_fast lin3e525_tick lin3e558_action lin3e570_row lin3e570_slots lin3e570_lift lin3e572_start
 lin3e583_lift lin3h50_lift.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Lemma new_loose P p v :
 RegA P -> (4100<=v-lin3e227_upper.tollL (Pnx P))%Z -> actionAt (Pnx P) v false p [] false p (singleton (Pnx P) v).
Proof.
 intros R B. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply onward. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
Theorem birth_longD d r G w (a:bool) (p y:nat) :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routeGate d r 5 G -> (4100<=u-lin3e227_upper.tollL (Pnx P))%Z -> emptySlots d r 5 G w [] ->
 exists z,routeActionsD P (rowIn d r) 5 4 a p y w a p y z /\
   emptySlots d r 9 (keptAt d r 5) z (singleton (Pnx P) u).
Proof.
 intros P u R G0 N E.
 destruct (action_still _ _ _ _ _ _ _ _ (new_loose P p u R N) eq_refl) as (Ri & _).
 exact (route_fourD d r 5 G w a p y [] a p y _ R eq_refl G0 E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))).
Qed.
End lin3i32_birth.

Module lin3i32_kind.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e532_budget lin3e93_sweep lin3h05_origin lin3h12_route lin3e560_gap lin3e582_path
 lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows lin3h14_open lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall
 lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h17_e546_gate
 lin3h22_values lin3e42_fast lin3e583_four lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h50_lift lin3h53_stack.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3e572_start.
Local Notation farK := lin3h61_kind.farK.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem root_runK FbN sk pk q (fn:nat->Z) u D (a:bool) (p y:nat) z w (mid:Q*tape) :
 7<=ka -> roomAtO true n (2*D+3+4*q-1) -> 2<=D -> RLk ka (2*(D+2*q)+3) -> readyK ka D ->
 (forall i, i<q -> fn (u+i)=@lin3h52_chain.amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z a p y w ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists dst, mid -[tm]->* dst /\ farK n FbN sk pk (2*(D+2*q)+3) (rowK ka (D+2*q) w) dst /\ readyK ka (D+2*q).
Proof.
 intros K7 Room D2 L Y E T FK.
 destruct (@lin3h52_chain.root_chainD true ka q D u fn a p y z a p y w ltac:(lia)
   D2 L Y E T) as (A & Y2).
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
 7<=ka -> roomAtO true n (2*D+3+16*q-1) -> RLk ka (2*(D+8*q)+3) -> readyK ka D ->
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
 { intros i Hi. rewrite (lin3i32_exit.two_amount ka d2 W U K (thirdDate h+i) R ltac:(unfold thirdDate;lia)).
   f_equal. unfold D,thirdDate. lia. }
 destruct (root_runK FbN sk pk (4*q) (rowIn d2 (amK ka)) (thirdDate h) D a p y z w mid K7
   ltac:(replace (2*D+3+4*(4*q)-1) with (2*D+3+16*q-1) by lia;exact Room) ltac:(unfold D;lia)
   ltac:(replace (2*(D+2*(4*q))+3) with (2*(D+8*q)+3) by lia;exact L) Y E A FK) as (dst & Run & FK2 & Y2).
 replace (D+2*(4*q)) with (D+8*q) in FK2,Y2 by lia.
 exists w,dst. exact (conj Run (conj FK2 (conj O' Y2))).
Qed.
Theorem irr_stackK FbN sk pk (l:rowsT) P0 f0 u0 h q z y0 t v (a:bool) (p y:nat) (mid:Q*tape) :
 let N:=cnt l q in let D:=2*S (thirdDate h)+2 in
 lin3i27_life.lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 q ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 routeActionsD P0 f0 u0 q a p y t a p y v ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists w y1 (dst:Q*tape), mid -[tm]->* dst /\
  farK n FbN sk pk (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l q) y1 v /\ readyK ka (D+8*N).
Proof.
 intros N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein T FK.
 destruct (stack_chainD l P0 f0 u0 q y0 t a p y a p y v Lk St T) as (y1 & A & St1).
 rewrite EP in A. fold N in A.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) N _ h _ _ _ _ _ _ _ _ Ein A) as A'.
 destruct (tower_runK FbN sk pk h N z y0 y1 a p y mid K7 ltac:(apply Room;lia) Lim Y EP2 R
   ltac:(lia) ltac:(lia) O A' FK) as (w & dst & Run & FK2 & O2 & Y2).
 exists w,y1,dst. exact (conj Run (conj FK2 (conj O2 (conj St1 Y2)))).
Qed.
End Kind.
End lin3i32_kind.

Module lin3i33_row.
Import Znumtheory Zpow_facts lin3e93_sweep lin3h12_route lin3e41_tow lin3e281_clear lin3e536_flow lin3e306_gap lin3e526_scan lin3e288_reserve
 lin3e537_cross lin3e271_full lin3e20_zone lin3e34_tr lin3e525_tick lin3h28_place lin3e297_interval lin3e297_threshold lin3e216_room lin3e214_end
 lin3e213_train lin3e230_cost lin3e227_upper lin3e257_div lin3e42_fast lin3h40_route lin3e583_block lin3e583_lift lin3e570_row lin3e570_slots
 lin3e570_lift lin3e566_core lin3h50_bridge lin3h50_lift lin3e570_quiet lin3e572_short lin3e551_read lin3e558_quiet lin3e552_scan lin3e227_room
 lin3e288_class lin3i32_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation routeGate := lin3e583_lift.routeGate.
Local Notation routePaid := lin3e583_block.routePaid.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Theorem odd_fourD d r h G z (a:bool) (p y:nat) t (b:bool) (e g:nat) v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) h 4 a p y z b e g w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (lin3e630_odd.odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transferD d _ _ _ _ _ a p y t b e g v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w. split.
 - apply (lin3h12_route.actions_joinD _ _ 3 h 1 _ _ _ _ a p y s _ _ _ _ (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))).
   exists b,e,g,w. split;[exact U|]. repeat split;reflexivity.
 - replace (h+4) with (S (h+3)) by lia.
   pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
   exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Lemma long_gate d r (G:N) :
 let P:=dP d in let C:=Pnx P in
 RegA P -> routePaid d r 0 -> (tollL C+4100+9*p4 (S C)<=Z.of_N G)%Z ->
 routeGate d r 5 G /\ (4100<=sentAt d r 5 G-tollL C)%Z /\
 (Z.of_N G-9*p4 (S C)<=sentAt d r 5 G<=Z.of_N G+p4 P)%Z.
Proof.
 intros P C R [F L] HG.
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 pose proof (lin3e297_saved.saved_bounds P G (rowPrice d r 5) (rowPrice d r 6) R X W J) as M.
 pose proof (lin3e274_return.next_scale P) as E. fold C in E.
 pose proof (lin3e297_interval.bill_interval P (rowPrice d r 8) (feeAt d r 5) R (proj1 L) (proj1 (proj2 L))) as Bi.
 fold C in Bi. rewrite p4plus in M. rewrite <-p4_eq in U.
 pose proof (four_pos (S C)) as PC. fold P in U.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as TC.
 change (localDate 0) with 5 in L. change (5+3) with 8 in L.
 assert (ES:sentAt d r 5 G=(thirdGap P (save P G (rowPrice d r 5) (rowPrice d r 6))-
    lin3e257_div.bill P (rowPrice d r 8) (feeAt d r 5)/15)%Z) by reflexivity.
 split;[|rewrite ES;lia].
 split;[exact F|]. split;[exact L|]. change (0<=thirdGap P (save P G (rowPrice d r 5) (rowPrice d r 6)))%Z. lia.
Qed.
Lemma long_seed (f:ldat) (u:Z) (t:nat) :
 RegA (dP f) -> LvD f -> dP f+dP f+7<=t -> (p4 t<=3*(u-tollL (dP f)))%Z -> seedRoom f u.
Proof.
 intros R D Ht Hu.
 destruct (lin3h28_place.long_ready (dP f) (dM f) t (u-tollL (dP f)) R (max_width f D) Ht Hu) as [A B].
 pose proof (proj2 (costs_positive (dP f) (proj1 R))). split;lia.
Qed.
Import lin3e532_budget lin3h12_route lin3e560_gap lin3e582_path lin3e233_mark lin3e233_train lin3e279_rows lin3e521_scale lin3e242_fall
 lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e20_zone lin3h17_e512_turn lin3h17_e546_gate lin3h22_values lin3h40_route
 lin3e583_four lin3e583_block lin3e572_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation present := lin3e570_row.present.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation savedWord := lin3e619_balance.savedWord.
Lemma rect_less e W x U K U' K' : U'<=U -> K'<=K -> lin3x17_row.rowRect e W x U K -> lin3x17_row.rowRect e W x U' K'.
Proof.
 intros HU HK (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 split;[intros u Hu;apply Hin;lia|]. split;[|exact Hcert].
 intros u k v A B C. apply Htest;lia.
Qed.
Section Merged.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Lemma in_x u : u<=U -> g u=x u.
Proof. intro H. symmetry. exact (lin3ex6u_c_h50_bridge.rect_input f W x U K R u H). Qed.
Definition pairRow (u:Z) : lst :=
 ([g 1],sixGap P,Some (lin3e271_full.train_cost P (g 0) (g 1)),Some (savedWord P (g 0) u)).
Theorem merged_ready (u:Z) (t:nat) :
 5<=P -> P+P+7<=t -> t+3<=Pnx P -> (p4 t<=3*(u-tollL P))%Z -> (u-tollL P<=96*p4 t)%Z ->
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 readyPair P (g 0) (g 1) u=[lvOf P (pairRow u)] /\
 present f r 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (pairRow u) a)]).
Proof.
 intros P5 T1 T2 Lo Hi.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Sd:seedRoom f u) by exact (long_seed f u t HR HD T1 Lo).
 pose proof (lin3ex6u_c_h50_bridge.rect_lone f W x U K R) as LA.
 pose proof (lin3ex6u_c_h50_bridge.rect_fund f W x U K R 1 ltac:(lia) ltac:(change (1/2) with 0;lia)) as [B1 _].
 change (rowList f r 1) with (@nil Z) in B1.
 pose proof (lin3h69_last.last_placed f W x t (Z.to_N (u-tollL P)) (rect_less f W x U K 2 1 ltac:(lia) ltac:(lia) R)
   P5 LA (conj T1 T2) ltac:(lia) ltac:(lia)) as Cr.
 cbv zeta in Cr. rewrite lin3h69_last.pl_form in Cr.
 rewrite <-(in_x 0 ltac:(lia)) in Cr. rewrite <-(in_x 1 ltac:(lia)),<-(in_x 2 ltac:(lia)) in Cr.
 pose proof (lin3h40_route.carriesR_short _ _ _ _ _ Cr) as Sh.
 destruct Cr as (_ & (S0 & H41 & (Ro & Th & _)) & _).
 split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[reflexivity|].
 split;[|split;[exact S0|]].
 - apply (lin3e638_slots.armed_present f r u (lastPaid P (g 2) [g 1])).
   split;[exact HR|]. split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[exact S0|].
   split;[reflexivity|].
   exact (proj1 (lin3e619_guard.pair_route f (g 0) (g 1) _ HR LA B1) Ro).
 - exists f,(@nil ldat),(pairRow u),(@nil lst). split;[reflexivity|]. split;[exact Sh|].
   split;[reflexivity|]. split;[reflexivity|]. intro a. reflexivity.
Qed.
Theorem merged_paid (u:Z) (pk:nat) (a:N) :
 present f r 2 (readyPair P (g 0) (g 1) u) -> scanned f (g 2) [g 1] ->
 payBand pk (S (Pnx P)) (N.to_nat (a-2)) ->
 emptySlots f r 3 (N.of_nat (N.to_nat (a-2))) [lvOf P (empty_row f (g 2) (pairRow u) a)] [].
Proof.
 intros Pr S0 [Y _].
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 set (wt:=[lvOf P (empty_row f (g 2) (pairRow u) a)]).
 assert (O:observed P (g 2) (readyPair P (g 0) (g 1) u) wt).
 { unfold readyPair. eapply keeping;[reflexivity|exact (proj1 S0)]. }
 assert (Hs:stocked P (dM f) wt).
 { unfold stocked,wt,empty_row. rewrite visible_row.
   change (B0of P (dM f)<=Z.of_N (a-2))%Z.
   apply large_B0;[exact HR|exact (max_width f HD)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (pk+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). rewrite N_nat_Z in Y. nia. }
 pose proof (hold_row f r 2 _ wt ltac:(lia) Pr O Hs) as P3.
 rewrite N2Nat.id.
 split;[exact P3|]. split;[|reflexivity].
 apply (row_clock _ _ _ _ _ P3). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
Qed.
End Merged.
End lin3i33_row.

Module lin3i33_ten.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e227_relay lin3h12_route
 lin3e582_path lin3e512_turn lin3h15_base lin3h15_e505_step lin3e41_tow lin3e281_clear lin3h14_open lin3e226_space lin3e526_scan lin3e537_cross
 lin3e20_zone lin3e223_place lin3e34_tr lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_cut lin3e525_tick lin3h22_values lin3h28_place
 lin3e297_threshold lin3e299_loose lin3e214_end lin3e213_train lin3e227_upper lin3e38_sz lin3e42_fast lin3e583_block lin3e570_row lin3e570_slots
 lin3e570_lift lin3e570_chain lin3e570_block lin3e570_ready lin3e565_seed lin3h50_bridge lin3h53_stack lin3h56_stack lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation singleton := lin3e572_start.singleton.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3i27_grow lin3e572_start lin3i32_tok lin3i32_exit lin3i32_birth lin3i33_row.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation tollL := lin3e227_upper.tollL.
Lemma pow4_pos c : 1<=4^c.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Lemma linked_less (l:rowsT) P0 f0 u0 q q' : q'<=q -> linked l P0 f0 u0 q -> linked l P0 f0 u0 q'.
Proof.
 intro H. induction l as [|[[d r] h] l IH];[exact (fun x=>x)|].
 intros (RA & Pay & EP & Ein & Lk). pose proof (Nat.pow_nonzero 4 (length l) ltac:(lia)) as Pl.
 assert (Hc:cnt l q'<=cnt l q) by (rewrite !cnt_len;nia).
 split;[exact RA|]. split;[intros i Hi;apply Pay;lia|]. split;[exact EP|].
 split;[intros i Hi;apply Ein;lia|exact (IH Lk)].
Qed.
Local Opaque lin3h22_values.amountAt.
Section Ten.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrBornK (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=3*4^(S m)-3 in let D:=2*S (thirdDate h)+2 in let C1:=rowP C (S (S m)) in
 exists sk pk tt (a:N) z y0 (u:Z),
  farK n FbN sk pk (2*D+3) (rowK ka D z) c /\ kindCase kd sk pk tt e1 /\
  (2<=a)%N /\ (p4 tt<=Z.of_N a<=11*p4 tt)%Z /\
  (Z.of_N (a-2)-9*p4 (S C1)<=u<=Z.of_N (a-2)+p4 (rowP C (S m)))%Z /\
  overRow d2 (amK ka) h z y0 /\ stackOver (rU 0 (S m)) y0 (singleton C1 u) /\ readyK ka D.
Definition irrArmed (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=5*4^(S m)-3 in let D:=2*S (thirdDate h)+2 in let C1:=rowP C (S (S m)) in
 let f:=dsc (S m) in let g:=rowIn f (bT (S m)) in
 exists sk pk tt z y0 (u:Z),
  farK n FbN sk pk (2*D+3) (rowK ka D z) c /\ kindCase kd sk pk tt e1 /\
  (p4 tt<=3*(u-tollL C1) /\ u-tollL C1<=96*p4 tt)%Z /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 (S m)) 2) y0 (readyPair C1 (g 0) (g 1) u) /\ readyK ka D.
Definition irrOverWord (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=6*4^(S m)-3 in let D:=2*S (thirdDate h)+2 in let C2:=rowP C (S (S (S m))) in
 exists sk pk tt rho v z y0 w,
  kindCase kd sk pk tt e1 /\ rho<4 /\ payBand pk (S C2) v /\
  farK n FbN (nextKind sk rho) (nextSize sk pk (S C2) rho) (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 (S m)) 3) y0 w /\
  emptySlots (dsc (S m)) (bT (S m)) 3 (N.of_nat v) w [] /\ readyK ka D.
End Ten.
Import lin3e221_loop lin3h12_route lin3e560_gap lin3e233_mark lin3e233_train lin3e279_rows lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_fall
 lin3e306_contact lin3e520_gaps lin3h30_ladder lin3e20_zone lin3h17_e546_gate lin3e583_four.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation routePaid := lin3e583_block.routePaid.
Section Ten.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition towerTen (m q:nat) (Wf:Z) (Uf Kf:nat) : Prop :=
 (forall j, j<=S m -> dP (dsc j)=rowP C (S j)) /\
 (forall j, j<=m -> RegA (dP (dsc j)) /\
    (forall t, t<=3*4^(m-j)-3+4^(m-j)*q -> routePaid (dsc j) (bT j) t) /\
    (forall u, u<=3*4^(m-j)-3+4^(m-j)*q -> rowIn (dsc (S j)) (bT (S j)) u=childClock (dsc j) (bT j) u)) /\
 (forall u, u<=3*4^(S m)-3+4^(S m)*q -> rowIn (dsc 0) (bT 0) u=childClock d2 (amK ka) u) /\
 rowRect (dsc (S m)) Wf (childClock (dsc m) (bT m)) Uf Kf /\ 9<=Uf /\ 4<=Kf.
Lemma ten_linked m q Wf Uf Kf : towerTen m q Wf Uf Kf -> forall c i, i+c=S m ->
 linked (rU i c) (dP (dsc (S m))) (rowIn (dsc (S m)) (bT (S m))) 0 q.
Proof.
 intros (EPs & T & _). induction c as [|c IH];intros i E;[exact I|].
 cbn [rowsUp linked]. assert (Ei:m-i=c) by lia. destruct (T i ltac:(lia)) as (RA & Pay & In1). rewrite Ei in Pay,In1.
 pose proof (pow4_pos c) as Pc.
 split;[exact RA|]. split.
 { intros j Hj. apply Pay. rewrite rows_cnt in Hj. exact Hj. }
 split.
 { destruct c as [|c'].
   - cbn [rowsUp botP]. rewrite (EPs (S m) (le_n _)). replace m with i by lia. rewrite (EPs i ltac:(lia)). reflexivity.
   - cbn [rowsUp botP]. rewrite (EPs (S i) ltac:(lia)),(EPs i ltac:(lia)). reflexivity. }
 split;[|exact (IH (S i) ltac:(clear - E Ei;lia))].
 intros j Hj. rewrite rows_cnt in Hj.
 destruct c as [|c'].
 - cbn [rowsUp botF botU]. replace (S m) with (S i) by lia. change (3*4^0-3+j) with j. change (0+j) with j.
   apply In1. change (4^0) with 1 in *. lia.
 - cbn [rowsUp botF botU]. pose proof (pow4_pos c') as Pc'. rewrite (Nat.pow_succ_r' 4 c') in *.
   replace (thirdDate (3*4^c'-3)+j) with (3*(4*4^c')-3+j) by (unfold thirdDate;lia).
   apply In1. lia.
Qed.
Lemma ten_clock m q Wf Uf Kf : towerTen m q Wf Uf Kf -> forall i, i<=4^(S m)*q ->
 botF (rU 0 (S m)) (rowIn (dsc (S m)) (bT (S m))) (botU (rU 0 (S m)) 0+i)=childClock d2 (amK ka) (3*4^(S m)-3+i).
Proof.
 intros (_ & _ & In0 & _) i Hi. cbn [rowsUp botF botU]. pose proof (pow4_pos m) as Pm.
 rewrite (Nat.pow_succ_r' 4 m) in *.
 replace (thirdDate (3*4^m-3)+i) with (3*(4*4^m)-3+i) by (unfold thirdDate;lia).
 apply In0. lia.
Qed.
Lemma ten_bottom m q Wf Uf Kf : towerTen m q Wf Uf Kf -> dP d2=C ->
 botP (rU 0 (S m)) (dP (dsc (S m)))=Pnx (dP d2).
Proof.
 intros (EPs & _) E2. rewrite E2. cbn [rowsUp botP]. rewrite (EPs 0 ltac:(lia)). reflexivity.
Qed.
Lemma kind_three kd sk pk tt e1 : kindCase kd sk pk tt e1 ->
 ((sk=lin3e626_kind.PlainB /\ pk+2=e1) \/ (sk=lin3e626_kind.DeathTrain /\ pk+2=e1) \/
  (sk=lin3e626_kind.FrozenV /\ pk=e1)) /\ pk<=tt<=e1+1 /\ e1<=pk+2 /\ pk<=e1.
Proof.
 intros [(_ & A & H1 & H2)|[(_ & A & H1 & H2)|(_ & A & H1 & H2)]].
 - split;[left;exact (conj A H1)|lia].
 - split;[right;left;exact (conj A H1)|lia].
 - split;[right;right;exact (conj A H1)|lia].
Qed.
Lemma armed_facts m q Wf Uf Kf (u:Z) kd sk pk tt e1 :
 let f:=dsc (S m) in let g:=rowIn f (bT (S m)) in let P:=dP f in
 towerTen m q Wf Uf Kf -> 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 kindCase kd sk pk tt e1 -> (p4 tt<=3*(u-tollL P) /\ u-tollL P<=96*p4 tt)%Z ->
 RegA P /\ P=rowP C (S (S m)) /\ 22<=e1 /\ e1+5<=Pnx P /\
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 present f (bT (S m)) 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (lin3i33_row.pairRow f (childClock (dsc m) (bT m)) u) a)]).
Proof.
 intros f g P. subst P g f. intros (EPs & Tr & In0 & Rf & HUf & HKf) He1 He2 KC [Lo Hi].
 assert (EC1:dP (dsc (S m))=rowP C (S (S m))) by exact (EPs (S m) (le_n _)).
 change (rowP C (S (S (S m)))) with (Pnx (rowP C (S (S m)))) in He2.
 assert (E8:8<=rowP C (S (S m))) by (change (rowP C (S (S m))) with (Pnx (rowP C (S m)));unfold Pnx;lia).
 rewrite <-EC1 in He1,He2,E8.
 destruct (kind_three _ _ _ _ _ KC) as (_ & Ht & Hp & _).
 pose proof Rf as (_ & HR & _).
 destruct (lin3i33_row.merged_ready (dsc (S m)) Wf (childClock (dsc m) (bT m)) Uf Kf Rf HUf HKf u tt ltac:(lia)
   ltac:(lia) ltac:(lia) Lo Hi) as (Sd & LA & B1 & _ & Pr & S0 & XT).
 split;[exact HR|]. split;[exact EC1|]. split;[lia|]. split;[exact He2|].
 exact (conj Sd (conj LA (conj B1 (conj Pr (conj S0 XT))))).
Qed.
End Ten.
Import lin3h12_route lin3e512_turn lin3h15_e505_step lin3e306_contact lin3e20_zone lin3h17_e512_turn lin3e213_train lin3h53_stack.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation merged := lin3e614_seed.merged.
Lemma line_less n d2 W U K h N h' N' : h<=h' -> h'+N'<=h+N ->
 lin3i27_life.lineOK n d2 W U K h N -> lin3i27_life.lineOK n d2 W U K h' N'.
Proof.
 intros H1 H2 (K7 & Room & Lim & EP2 & R & HU & HK).
 split;[exact K7|]. split;[intros Q0 HQ;apply Room;unfold thirdDate in *;lia|].
 split;[refine (@lin3h17_e546_cut.prior_limit true (level n) _ _ ltac:(lia) _ Lim);unfold thirdDate;lia|].
 split;[exact EP2|]. split;[exact R|]. lia.
Qed.
Section Rho.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem exit_rho FbN sk pk (l:rowsT) P0 f0 u0 h z y0 t wf Pc (mid:Q*tape) :
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in let q:=S (Pnx Pc) in
 lin3i27_life.lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 1 ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 exitTok P0 (f0 u0) q t wf -> RegA Pc -> directGuard sk pk q ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists rho (a:BinNums.N) w y1 (dst:Q*tape), rho<4 /\ (2<=a)%N /\ payBand pk q (N.to_nat (a-2)) /\ mid -[tm]->+ dst /\
  farK n FbN (nextKind sk rho) (nextSize sk pk q rho) (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (wf a) /\ readyK ka (D+8*N).
Proof.
 intros N D q (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein V RAc DG FK.
 assert (K6:6<=ka) by lia.
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 destruct (tok_stack l true 0 0 P0 f0 u0 q y0 t wf Lk St V) as (s1 & wf1 & A4 & V4 & St4).
 pose proof (cnt_pos l 1 (le_n _)) as C1. fold N in C1,A4,V4.
 set (c1n:=N-1) in *. assert (Ec:N=S c1n) by (unfold c1n;lia). clearbody c1n.
 rewrite EP in A4,V4.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h _ _ _ _ _ _ _ _
   (fun i Hi=>Ein i ltac:(lia)) A4) as A4'.
 rewrite (Ein c1n ltac:(lia)) in V4.
 destruct (lin3i32_kind.tower_runK n d2 W U K FbN sk pk h c1n z y0 s1 true 0 0 mid K7
   ltac:(apply Room;unfold D,thirdDate;(clear - Ec N;lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;(clear - Ec N;lia))
   Y EP2 R ltac:(clear - Ec HU N;lia) ltac:(clear - Ec HK N;lia) O A4' FK) as (w2 & c2 & Run2 & FK2 & O2 & Rd2).
 set (h4:=h+c1n) in *.
 assert (ED4:2*S (thirdDate h)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;lia).
 rewrite ED4 in FK2,Rd2.
 destruct (tok_one d2 (amK ka) h4 w2 s1 q wf1 true 0 0 RA2
   (lin3h53_stack.rect_paidN d2 W (amF ka) U K (S h4) R ltac:(unfold h4;lia) ltac:(unfold h4;lia))
   O2 V4) as (s2 & wf2 & A5 & V5 & O5).
 rewrite EP2 in A5,V5.
 set (D4:=2*S (thirdDate h4)+2) in *.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK ka) (thirdDate h4+i)=@lin3h52_chain.amtD true ka (D4+2*i)).
 { intros i Hi. rewrite (lin3i32_exit.two_amount ka d2 W U K (thirdDate h4+i) R ltac:(unfold thirdDate,h4;lia)).
   f_equal. unfold D4,thirdDate. clear - h4;lia. }
 destruct (lin3i32_kind.root_runK n FbN sk pk 3 (rowIn d2 (amK ka)) (thirdDate h4) D4 true 0 0 w2 s2 c2 K7
   ltac:(apply Room;unfold D4,thirdDate,h4;(clear - Ec N h4;lia)) ltac:(unfold D4;(clear - h4;lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D4,thirdDate,h4;(clear - D4 ED4 Ec N h4;lia))
   Rd2 (fun i Hi=>Eamt i ltac:(clear - Hi;lia)) A5 FK2) as (c3 & Run3 & FK3 & Rd3).
 set (D5:=D4+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3i32_root.tok_root true ka D5 _ q s2 wf2 ltac:(clear - K7;lia)
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D5,D4,thirdDate,h4;(clear - D4 ED4 Ec N h4;lia))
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
 destruct (XK Ed RAc eq_refl DG ltac:(intros _;unfold Q5;(clear - D4 D5;lia))
   ltac:(apply Room;unfold Q5,D5,D4,thirdDate,h4;(clear - D4 ED4 Ec N h4;lia)) Sh' FK3) as (a & c4 & A2 & PB & Run4 & FK4).
 rewrite (Ew' a) in FK4. replace (S Q5) with (2*(D5+2)) in FK4 by (unfold Q5;(clear - D5;lia)).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN _ _ (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;(clear - D4 D5;lia))
   ltac:(apply Room;unfold D5,D4,thirdDate,h4;(clear - Ec N h4;lia)) B3' FK4) as (c5 & Run5 & FK5).
 assert (EDf:D+8*N=D5+2) by (unfold D,D5,D4,thirdDate,h4;(clear - D4 ED4 Ec N h4;lia)).
 assert (Ehf:h+N=S h4) by (unfold h4;(clear - D D4 D5 ED4 EDf Ec N h4;lia)).
 exists (bres (lin3e626_leaf.leafReading (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)))),a,(wf2 a),(wf1 a),c5.
 split;[destruct (bres_spec (lin3e626_leaf.leafReading (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)))) as (dd & _ & Hb);exact Hb|].
 split;[exact A2|]. split;[exact PB|]. split.
 { apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run2 Run3)).
   exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 rewrite EDf. split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by (clear - D4 D5;lia).
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by (clear - D5;lia). replace (2*(D5+2)+3) with (2*D5+7) by (clear - D5;lia). exact FK5. }
 split;[rewrite Ehf;exact (O5 a)|]. split;[exact (St4 a)|].
 replace (D5+2-2) with D5 by (clear - D4 D5;lia). exact Rd6.
Qed.
End Rho.
Section Ten.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrBornK := (lin3i33_ten.irrBornK n d2 dsc).
Local Notation irrArmed := (lin3i33_ten.irrArmed n d2 dsc).
Local Notation irrOverWord := (lin3i33_ten.irrOverWord n d2 dsc).
Local Notation towerTen := (lin3i33_ten.towerTen n d2 dsc).
Local Notation ten_linked := (lin3i33_ten.ten_linked n d2 dsc).
Local Notation ten_clock := (lin3i33_ten.ten_clock n d2 dsc).
Local Notation ten_bottom := (lin3i33_ten.ten_bottom n d2 dsc).
Local Notation kind_three := (lin3i33_ten.kind_three dsc).
Local Notation armed_facts := (lin3i33_ten.armed_facts n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_born FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (8*4^m-3) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m ->
 rowP C (S (S m))+6<=e1 ->
 irrFailed n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrBornK FbN m kd e1 dst.
Proof.
 intros L T He (sk & pk & tt & a & z & y1 & w & FK & KC & A2 & Bt & O & St & E & Rd).
 pose proof (pow4_pos m) as Pm.
 pose proof T as T'. destruct T as (T & LA & IB).
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (dn:=dsc m) in *. set (rn:=bT m) in *. set (P:=dP dn) in *.
 assert (EC1:Pnx P=rowP C (S (S m))) by (rewrite EP;reflexivity).
 assert (Tt:rowP C (S (S m))+4<=tt).
 { destruct KC as [(_ & _ & H1 & H2)|[(_ & _ & H1 & H2)|(_ & _ & H1 & H2)]];lia. }
 rewrite <-EC1 in Tt.
 assert (HG:(tollL (Pnx P)+4100+9*p4 (S (Pnx P))<=Z.of_N (a-2))%Z).
 { pose proof (lin3e299_loose.toll_room (Pnx P) (proj2 (proj2 RA))) as TR.
   pose proof (lin3h12_route.four_le (S (Pnx P)+3) tt ltac:(lia)) as F4.
   rewrite p4plus in F4. change (p4 3) with 64%Z in F4. pose proof (four_pos (S (Pnx P))). lia. }
 destruct (long_gate dn rn (a-2) RA (Pay0 0 ltac:(lia)) HG) as (G0 & Toll & Band).
 destruct (birth_longD dn rn (a-2) w true 0 0 RA G0 Toll E) as (z' & Act & E9).
 assert (O9:overRow dn rn 0 z' (singleton (Pnx P) (sentAt dn rn 5 (a-2)))).
 { unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv dn rn 0 (Pay0 0 ltac:(lia))))). exact E9. }
 pose proof (tower_linked n d2 dsc m T' m 0 ltac:(lia)) as Lk9. fold dn rn P in Lk9.
 pose proof (tower_bottom n d2 dsc m T' EP2) as Bot. fold dn P in Bot.
 pose proof (tower_clock n d2 dsc m T') as Clk. fold dn rn in Clk.
 set (l0:=rU 0 m) in *.
 assert (Cn:forall q, cnt l0 q=4^m*q) by (intro q;unfold l0;apply rows_cnt).
 remember (4^m) as q4 eqn:Eq4.
 assert (Lk4:linked (moved l0 5) P (rowIn dn rn) 5 4).
 { apply (linked_moved l0 P (rowIn dn rn) 0 5 4). apply linkedC_linked. exact Lk9. }
 assert (Bot4:botP (moved l0 5) P=Pnx (dP d2)) by (rewrite botP_moved;exact Bot).
 pose proof (botU_moved l0 0 5) as BU. change (0+5) with 5 in BU.
 assert (Ein:forall i, i<cnt (moved l0 5) 4 ->
   botF (moved l0 5) (rowIn dn rn) (botU (moved l0 5) 5+i)=childClock d2 (amK ka) (8*q4-3+i)).
 { intros i Hi. rewrite cnt_moved,Cn in Hi. rewrite botF_moved,BU,Cn.
   replace (botU l0 0+q4*5+i) with (botU l0 0+(q4*5+i)) by lia. rewrite Clk by lia. f_equal. lia. }
 assert (L4:lin3i27_life.lineOK n d2 W U K (8*q4-3) (cnt (moved l0 5) 4)).
 { rewrite cnt_moved,Cn. replace (q4*4) with (4*q4) by lia. exact L. }
 destruct (lin3i32_kind.irr_stackK n d2 W U K FbN sk pk (moved l0 5) P (rowIn dn rn) 5 (8*q4-3) 4 z y1 w z' true 0 0 mid
   L4 Rd O St Lk4 Bot4 Ein Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (5+4) with 9 in St2.
 pose proof (stack_snoc _ _ _ _ _ _ _ St2 O9) as St3.
 pose proof (rows_moved n d2 dsc m 0) as RM. change (0+m) with m in RM. fold l0 dn rn in RM. rewrite RM in St3.
 assert (Eh:8*q4-3+q4*4=3*4^S m-3) by (rewrite (Nat.pow_succ_r' 4 m),<-Eq4;lia).
 assert (ED:2*S (thirdDate (8*q4-3))+2+8*(q4*4)=2*S (thirdDate (3*4^S m-3))+2)
   by (rewrite <-Eh;unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2. subst P. cbv zeta in Band. rewrite EC1 in St3,Band.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,a,w2,y2. exists (sentAt dn rn 5 (a-2)).
 split;[exact FK2|]. split;[exact KC|]. split;[exact A2|]. split;[exact Bt|].
 split;[rewrite <-EP;exact Band|]. split;[exact O2|]. split;[exact St3|exact Rd2].
Qed.
Theorem irr_armed FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (3*4^(S m)-3) (2*4^(S m)) -> towerTen m 10 Wf Uf Kf ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrBornK FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrArmed FbN m kd e1 dst.
Proof.
 intros L T He1 He2 (sk & pk & tt & a & z & y0 & u & FK & KC & A2 & Bt & Bu & O & St & Rd).
 pose proof T as (EPs & Tr & In0 & Rf & HUf & HKf).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (f:=dsc (S m)) in *. set (g:=rowIn f (bT (S m))).
 assert (EC1:dP f=rowP C (S (S m))) by exact (EPs (S m) (le_n _)).
 pose proof Rf as (_ & HR & _).
 destruct (kind_three _ _ _ _ _ KC) as (_ & Ht & Hp & _).
 assert (Lo:(p4 tt<=3*(u-tollL (dP f)) /\ u-tollL (dP f)<=96*p4 tt)%Z).
 { rewrite EC1. change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in *.
   set (Pm:=rowP C (S m)) in *.
   assert (RS:RegSz (Pnx Pm)) by (rewrite <-EC1;exact (proj1 HR)).
   pose proof (lin3e299_loose.toll_room (Pnx Pm) RS) as TR.
   pose proof (proj2 (costs_positive (Pnx Pm) RS)) as TP.
   pose proof (lin3h12_route.four_le (S (Pnx Pm)+3) tt ltac:(lia)) as F4.
   rewrite p4plus in F4. change (p4 3) with 64%Z in F4.
   pose proof (lin3h12_route.four_le Pm (S (Pnx Pm)) ltac:(unfold Pnx;lia)) as F5.
   pose proof (four_pos Pm). lia. }
 destruct (armed_facts m 10 Wf Uf Kf u kd sk pk tt e1 T He1 He2 KC Lo)
   as (_ & _ & _ & _ & Sd & LA & B1 & _).
 fold f g in Sd,LA,B1.
 assert (Ri1:Rise (dP f) (g 0) (singleton (dP f) u) (merged (dP f) (g 0) u)).
 { destruct Sd as [_ Sd]. exact (lin3h28_place.loose_merge f (g 0) u LA ltac:(lia) ltac:(lia)). }
 assert (Act:routeActionsD (dP f) g 0 2 true 0 0 (singleton (dP f) u) true 0 0 (readyPair (dP f) (g 0) (g 1) u)).
 { exists true,0,0,(merged (dP f) (g 0) u).
   split;[exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri1))|].
   exists true,0,0,(readyPair (dP f) (g 0) (g 1) u).
   split;[exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _
     (proj1 (lin3e619_place.arm_pair f (g 0) (g 1) u Sd LA B1))))|]. repeat split;reflexivity. }
 pose proof (ten_linked m 10 Wf Uf Kf T (S m) 0 eq_refl) as Lk. fold f g in Lk.
 pose proof (ten_bottom m 10 Wf Uf Kf T EP2) as Bot. fold f in Bot.
 pose proof (ten_clock m 10 Wf Uf Kf T) as Clk. fold f g in Clk.
 set (l:=rU 0 (S m)) in *.
 assert (Cn:forall q, cnt l q=4^(S m)*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos (S m)) as Pq. remember (4^(S m)) as Q4 eqn:Eq4.
 rewrite <-EC1 in St.
 destruct (lin3i32_kind.irr_stackK n d2 W U K FbN sk pk l (dP f) g 0 (3*Q4-3) 2 z y0 _ _ true 0 0 mid
   ltac:(rewrite Cn;replace (Q4*2) with (2*Q4) by (clear;lia);exact L) Rd O St (linked_less _ _ _ _ 10 2 ltac:(clear;lia) Lk) Bot
   ltac:(intros i Hi;rewrite Cn in Hi;apply Clk;(clear - Hi;lia)) Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite Cn in FK2,O2,Rd2.
 assert (Eh:3*Q4-3+Q4*2=5*Q4-3) by lia.
 assert (ED:2*S (thirdDate (3*Q4-3))+2+8*(Q4*2)=2*S (thirdDate (5*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,w2,y2. exists u. cbv zeta. rewrite <-Eq4. fold f g. rewrite <-EC1.
 split;[exact FK2|]. split;[exact KC|]. split;[exact Lo|]. split;[exact O2|]. split;[exact St2|exact Rd2].
Qed.
Theorem irr_over FbN m kd e1 Wf Uf Kf (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (5*4^(S m)-3) (4^(S m)) -> towerTen m 10 Wf Uf Kf ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrArmed FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrOverWord FbN m kd e1 dst.
Proof.
 intros L T He1 He2 (sk & pk & tt & z & y0 & u & FK & KC & Lo & O & St & Rd).
 pose proof T as (EPs & Tr & In0 & Rf & HUf & HKf).
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (armed_facts m 10 Wf Uf Kf u kd sk pk tt e1 T He1 He2 KC ltac:(rewrite (EPs (S m) (le_n _));exact Lo))
   as (HR & EC1 & E22 & E5 & Sd & LA & B1 & Pr & S0 & XT).
 set (f:=dsc (S m)) in *. set (g:=rowIn f (bT (S m))) in *.
 destruct (kind_three _ _ _ _ _ KC) as (K3 & Ht & Hp & Hq).
 assert (DG:directGuard sk pk (S (Pnx (dP f)))).
 { apply (lin3h61_kind.guard_three sk pk (S (Pnx (dP f))) e1 E22 ltac:(lia)
     ltac:(rewrite EC1;change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in *;unfold Pnx in *;lia) K3). }
 pose proof (ten_linked m 10 Wf Uf Kf T (S m) 0 eq_refl) as Lk. fold f g in Lk.
 pose proof (ten_bottom m 10 Wf Uf Kf T EP2) as Bot. fold f in Bot.
 pose proof (ten_clock m 10 Wf Uf Kf T) as Clk. fold f g in Clk.
 set (l:=rU 0 (S m)) in *.
 assert (Cn:forall q, cnt l q=4^(S m)*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos (S m)) as Pq. remember (4^(S m)) as Q4 eqn:Eq4.
 pose proof (botU_moved l 0 2) as BU. change (0+2) with 2 in BU.
 rewrite <-EC1 in St.
 destruct (exit_rho n d2 W U K FbN sk pk (moved l 2) (dP f) g 2 (5*Q4-3) z y0 _ _ (dP f) mid
   ltac:(rewrite cnt_moved,Cn;replace (Q4*1) with Q4 by (clear;lia);exact L) Rd O St
   (linked_moved l (dP f) g 0 2 1 (linked_less _ _ _ _ 10 3 ltac:(clear;lia) Lk))
   ltac:(rewrite botP_moved;exact Bot)
   ltac:(intros i Hi;rewrite cnt_moved,Cn in Hi;rewrite botF_moved,BU,Cn;
         replace (botU l 0+Q4*2+i) with (botU l 0+(Q4*2+i)) by (clear - l;lia);rewrite Clk by (clear - Hi;lia);f_equal;(clear - Eq4 Pq;lia))
   XT HR DG FK) as (rho & a & w2 & y2 & dst & Hr & A2 & PB & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (2+1) with 3 in St2.
 assert (Eh:5*Q4-3+Q4*1=6*Q4-3) by lia.
 assert (ED:2*S (thirdDate (5*Q4-3))+2+8*(Q4*1)=2*S (thirdDate (6*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 pose proof (lin3i33_row.merged_paid f Wf (childClock (dsc m) (bT m)) Uf Kf Rf HUf HKf u pk a Pr S0 PB) as E3.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,rho. exists (N.to_nat (a-2)). exists w2,y2. eexists. cbv zeta. rewrite <-Eq4.
 change (rowP C (S (S (S m)))) with (Pnx (rowP C (S (S m)))). rewrite <-EC1.
 split;[exact KC|]. split;[exact Hr|]. split;[exact PB|]. split;[exact FK2|]. split;[exact O2|].
 split;[exact St2|]. split;[exact E3|exact Rd2].
Qed.
End Ten.
End lin3i33_ten.

Module lin3i35_ten.
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3h30_ladder lin3e39_inst lin3h17_e546_gate lin3h22_values lin3e41_fin lin3e302_pure
 lin3e39_ncfz lin3h32_line lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h36_four lin3h41_four lin3i27_grow lin3i27_rect
 lin3h57_corner lin3i31_slack lin3i31_base lin3i31_tower lin3i34_ten lin3i33_ten lin3i35_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma root_threeN t U' : (1<=t)%nat -> (210*t<=U')%nat ->
 cfL (lamT 2) (52*t-4) (26*t-2)*coefAt 4 1<=wt U'.
Proof.
 intros T HU. pose proof (lin3h41_four.lam_low 2) as L4.
 pose proof (p2_cf _ _ (lamT 2) (52*t-4) (26*t-2) ltac:(lia) p2_lam4 ltac:(lia)) as F.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (under_wt _ _ (2*1) (2*t) 4 _ _ F F2 ltac:(lia)) as Y.
 apply (Z.le_trans _ _ _ Y). apply wt_mono. lia.
Qed.
Import lin3e532_budget lin3e226_space lin3e20_zone lin3e223_place.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3i27_grow.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Theorem three_exact ka : (9<=ka)%nat -> liftsAt ka ->
 rowRect (e4 ka 0) (W4 ka (coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (52*4^(ka-6)-4) (26*4^(ka-6)-2).
Proof.
 intros K Lf. pose proof (t_big ka ltac:(lia)) as T.
 apply (lin3h53_three.three_clock ka 0 (208*4^(ka-6)+48) (104*4^(ka-6)+24) _ _ (210*4^(ka-6)) K).
 - apply (lin3i34_line.root_wide ka _ K). lia.
 - apply (lin3i34_line.root_wide ka _ K). lia.
 - exact Lf.
 - exact (lin3i34_ten.two_wide ka 17 17 0 K).
 - lia.
 - lia.
 - lia.
 - apply root_threeN;lia.
Qed.
Lemma dsc_chain ka i : (9<=ka)%nat -> (i<=195+ka)%nat -> lin3e41_tow.ChD (dscG ka i) (dscG ka (S i)).
Proof.
 intros K Hi. destruct i as [|i].
 - exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) 0 0 0 0 ltac:(lia)).
 - cbn [dscG].
   destruct (row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) i) as (c & h & a & b & w & E).
   rewrite E.
   destruct (lin3ex6_next.widths_wide ka (S (2+i)) ltac:(lia) ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka (2+i) c h a b w ucb3 (lin3e270_range.span ka (S (2+i))) 0 0 0 ltac:(lia) ltac:(lia)).
Qed.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation WG := (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5).
Theorem tower_ten : (9<=ka)%nat -> liftsAt ka ->
 lin3i33_ten.towerTen n d2 (dscG ka) (ka-6) 10 (WG (ka-6)%nat) 9 4.
Proof.
 intros K Lf. pose proof (t_big ka ltac:(lia)) as T.
 pose proof (three_exact ka K Lf) as R3.
 set (M:=(ka-6)%nat) in *.
 assert (PM:(2*M<=4^M)%nat) by (clear;generalize M;intro m;induction m as [|m IH];[cbn;lia|rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 4 m ltac:(lia));lia]).
 assert (RL1:RL ka (4*(211*4^M)+24)) by (apply (lin3i34_line.root_wide ka _ K);fold M;lia).
 assert (RL2:RL ka (4*(211*4^M+9)+24)) by (apply (lin3i34_line.root_wide ka _ K);fold M;lia).
 pose proof (lin3ex6u_c_x03_v_i35_chain.tower_exact ka 0 M (3*4^M) (211*4^M) x3 K ltac:(unfold M;lia)
   ltac:(rewrite !Nat.pow_succ_r';lia) ltac:(rewrite !Nat.pow_succ_r';lia) RL1 RL2 R3) as TR.
 cbv zeta in TR.
 assert (R0:rowRect (dscG ka 0) (W4 ka (coefAt 4 1))
   (childClock (lowD d2 (dscG ka) 0) (lowR n d2 (dscG ka) 0)) (52*4^M-4) (26*4^M-2)).
 { cbn [lowD lowR]. exact R3. }
 assert (RS:forall i, (i<=M)%nat -> rowRect (dscG ka (S i)) (WG i)
   (childClock (lowD d2 (dscG ka) (S i)) (lowR n d2 (dscG ka) (S i))) (UfN M i) (KfN M i)).
 { intros i Hi. destruct (TR i Hi) as (R & _). rewrite (clock_eq n kc jc kk i) in R. exact R. }
 clear TR R3 RL1 RL2.
 unfold lin3i33_ten.towerTen.
 split;[intros i _;exact (dsc_size ka i)|]. split;[|split].
 - intros i Hi. split;[rewrite dsc_size;exact (regA_row ka _ ltac:(lia))|]. split.
   + intros t Ht. rewrite (baseT_low n d2 (dscG ka) i).
     destruct i as [|i].
     * rewrite Nat.sub_0_r in Ht.
       exact (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ _ R0 t ltac:(lia) ltac:(lia)).
     * pose proof (pow4_one (M-S i)) as Pc.
       assert (E2:(4^(M-i)=4*4^(M-S i))%nat) by (replace (M-i)%nat with (S (M-S i)) by lia;apply Nat.pow_succ_r').
       exact (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ _ (RS i ltac:(lia)) t ltac:(unfold UfN;rewrite E2;lia) ltac:(unfold KfN;rewrite E2;lia)).
   + intros u _. cbn [baseT].
     exact (clock_link (dscG ka i) (dscG ka (S i)) _ u (dsc_chain ka i K ltac:(lia))).
 - intros u _. cbn [baseT].
   exact (clock_link d2 (dscG ka 0) _ u (ch34_K ka kc jc kk (ka+9) (S (ka+9)) 0 ltac:(lia))).
 - pose proof (RS M (le_n _)) as R. cbn [lowD lowR] in R.
   replace (UfN M M) with 9%nat in R by (unfold UfN;rewrite Nat.sub_diag;reflexivity).
   replace (KfN M M) with 4%nat in R by (unfold KfN;rewrite Nat.sub_diag;reflexivity).
   exact (conj R (conj (le_n 9) (le_n 4))).
Qed.
End Rows.
End lin3i35_ten.
