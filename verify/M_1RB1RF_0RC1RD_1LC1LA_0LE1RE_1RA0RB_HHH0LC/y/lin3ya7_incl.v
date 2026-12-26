(* lin3ya7_incl, by hand (stage lin3ya7): THE LINE PRODUCT OVER THE EXITS, lineN, and lineT inside it.
   lineV = (pass stop, passG) or (fourLift, liftG) or (fullLine with a spent marker 0, goneG), its three stop tests and its table arguments; lineN = lineV at passM, bandT, fullPass: rows from tabA (rowsK, or the old table rowsT), roots from rootAll; low roots of cut remainder 1 and 3 through asLow (rootThird with its two bumped tables); every root with every stop kind.
   incl_lineT : lineT accepts -> lineN accepts, at every width.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3xf3_level lin3xf3_olevel lin3e257_measured lin3e573_order lin3ex6_open lin3h05_origin lin3h17_e546_gate lin3h92_meter lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x12_guard lin3xg2_dates lin3xs6_z_xg2_kind lin3ex6u_y01h_orbit lin3xe1_wire lin3exe_level lin3ya0_z_exe_level lin3ya0_z_exe_zero lin3ya0_z_exeb_level lin3ya0_z_ex6u_level lin3ya0_z_xe5_level lin3ya0_z_xg2_level lin3ya0_z_xk4_wide lin3ya0_z_xf3_olevel lin3ya0_z_xf3_qlevel lin3ya0_z_xf3_level lin3ya3_z_xs4_line lin3ya3_z_xu1_pass lin3ya8_z_xt1_lnum lin3ya0_z_w48_c_x40_num lin3ya0_width lin3xh0_reg lin3y03_num.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3xg2_level lin3xh0_line lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_roots lin3ya7_rest lin3ya7_inst lin3ya7_fast lin3ya7_third.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
(* THE OLD TABLE gives rows for any root and any end date *)
Theorem tabT_given : tableGiven tableT.
Proof.
 intros N r m CR QE K V Lf Li Ro Lt Es Ee T. unfold tableT in T. set (D:=datesZ (N-2) (lCut r)) in *.
 assert (KM:level N=N-2+6) by (clear - K;unfold level in *;lia). assert (K7:7<=level N) by (clear - K;lia).
 pose proof (quo_range (lU r)) as Qx.
 pose proof (chain_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Ch. pose proof (nums_ok N _ (indexC r) m _ _ _ D _ _ K7 V Qx T) as Nm.
 pose proof (sizes_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Sz. pose proof (ties_ok N _ (indexC r) m _ _ _ D _ _ V Qx T) as Ti. pose proof (growth_ok N _ (indexC r) m _ _ _ D _ _ V Qx T CR QE Es Ee) as Gz.
 apply given_fact. do 9 eexists. split;[exact (orbit_G _ _ _ _ _ _ _ _ _ _ K7 (lin3ex6u_y01h_orbit.orbit_all N _ m _ _ _ _ _ K KM Lf Li Ro Ch Nm Sz Ti))|].
 split;[exact (shape_all N _ m _ _ _ _ _ Ch Ti)|]. split;[rewrite count_all;clear - KM;unfold level in KM;lia|]. split;[exact (grow_all N _ m _ _ _ _ _ K KM Ch CR QE Lt Gz)|].
 split;[exact (fun f0=>rows_all N _ m _ _ _ _ _ K KM Lf Li Ch Nm Sz Ti CR QE Lt Gz f0)|]. intro f0. rewrite last_all,(front_ok N _ (indexC r) _ _ _ D _ _ Qx T). reflexivity.
Qed.
Definition tabOr (a b:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if a N r then true else b N r.
Theorem tab_or a b : tableGiven a -> tableGiven b -> tableGiven (tabOr a b).
Proof. intros A B N r m CR QE K V Lf Li Ro Lt Es Ee H. unfold tabOr in H. destruct (a N r) eqn:E;[exact (A N r m CR QE K V Lf Li Ro Lt Es Ee E)|exact (B N r m CR QE K V Lf Li Ro Lt Es Ee H)]. Qed.
Definition tabA : nat->LineLevel->bool := tabOr tabK tableT.
Definition tabA_given : tableGiven tabA := tab_or _ _ tabK_given tabT_given.
(* a stored low root (cut remainder 1 or 3) may carry any root tag: read it as an occupied root *)
Definition isLow (t:nat) : bool := if Nat.eqb t 1 then true else Nat.eqb t 3.
Definition asLow (r:LineLevel) : LineLevel := if isLow (lT r) then Build_LineLevel Empty (lS r) (lM r) (lT r) (lQ r) (lU r) (lCut r) else r.
Lemma low_q r : lQ (asLow r)=lQ r. Proof. unfold asLow. destruct (isLow (lT r));reflexivity. Qed.
(* EVERY ROOT for one rest test, the table an argument: ordinary, empty, lean, low of cut remainder 1; the low root of cut remainder 3 has its own two bumped tables *)
Definition overAll (tab:nat->LineLevel->bool) (t:(nat->LineLevel->bool)->(nat->LineLevel->bool)->restTest) : restTest :=
 orT (t tab rootAll) (fun N r=>orT (t tab rootAll) (orT (t tabLow rootThird) (t tabCross rootThird)) N (asLow r)).
Theorem over_rest tab kd t : tableGiven tab -> (forall tab root,coreGives tab root -> restsK kd (t tab root)) -> restsK kd (overAll tab t).
Proof.
 intros Tab H. pose proof (H _ _ (core_plain tab rootAll Tab all_gives)) as A. apply orTK;[exact A|]. pose proof (orTK _ _ _ A (orTK _ _ _ (H _ _ coreL) (H _ _ coreX))) as L.
 intros N r T. pose proof (L N (asLow r) T) as (B & C). rewrite low_q in C. exact (conj B C).
Qed.
(* THE LINE PRODUCT: the table and the three stop tests are arguments *)
Definition lineV (p0 p1 p2:passTest) (tab:nat->LineLevel->bool) : nat->anyLine->bool := orL (lineG p0 (overAll tab passG)) (orL (lineG p1 (overAll tab liftG)) (lineG p2 (overAll tab goneG))).
Theorem lineV_line p0 p1 p2 tab : passK KPass p0 -> passK KLift p1 -> passK KFull p2 -> tableGiven tab -> lineSoundF (lineV p0 p1 p2 tab).
Proof.
 intros P0 P1 P2 Tab. exact (orL_line _ _ (lineK_sound KPass _ _ P0 (over_rest tab _ _ Tab (fun tab root C=>rests_pass tab root C)))
  (orL_line _ _ (lineK_sound KLift _ _ P1 (over_rest tab _ _ Tab (fun tab root C=>rests_liftboth tab root C))) (lineK_sound KFull _ _ P2 (over_rest tab _ _ Tab (fun tab root C=>rests_full tab root C))))).
Qed.
Lemma or_l a b N t : orL a b N t=true -> a N t=true \/ b N t=true.
Proof. unfold orL. destruct (a N t);[left;reflexivity|right;assumption]. Qed.
Lemma or_a a b N t : a N t=true -> orL a b N t=true. Proof. intro H. unfold orL. rewrite H. reflexivity. Qed.
(* wider stop tests and a wider table accept more *)
Section Keep.
Variables tab tab' : nat -> LineLevel -> bool.
Hypothesis TT : forall N r,tab N r=true -> tab' N r=true.
Lemma over_keep (t:(nat->LineLevel->bool)->(nat->LineLevel->bool)->restTest) N : (forall root r,t tab root N r=true -> t tab' root N r=true) -> forall r,overAll tab t N r=true -> overAll tab' t N r=true.
Proof.
 intros H r A. unfold overAll in *. unfold orT in *. destruct (t tab rootAll N r) eqn:E;[rewrite (H _ _ E);reflexivity|]. destruct (t tab' rootAll N r);[reflexivity|].
 destruct (t tab rootAll N (asLow r)) eqn:E2;[rewrite (H _ _ E2);reflexivity|]. destruct (t tab' rootAll N (asLow r));[reflexivity|exact A].
Qed.
Lemma pass_keep N root r : passG tab root N r=true -> passG tab' root N r=true.
Proof. unfold passG. intro H. apply lazy_and in H. apply lazy_and. destruct H as (A & B). exact (conj A (TT _ _ B)). Qed.
Lemma late_keep N root r : lateG tab root N r=true -> lateG tab' root N r=true.
Proof. unfold lateG. intro H. apply lazy_and in H. apply lazy_and. destruct H as (A & B). exact (conj A (TT _ _ B)). Qed.
Lemma gone_keep N root r : goneG tab root N r=true -> goneG tab' root N r=true.
Proof. unfold goneG. intro H. apply lazy_and in H. apply lazy_and. destruct H as (A & B). exact (conj A (TT _ _ B)). Qed.
Lemma lift_keep N root r : liftG tab root N r=true -> liftG tab' root N r=true.
Proof.
 unfold liftG. destruct (lateG tab root N r) eqn:E;[intros _;rewrite (late_keep _ _ _ E);reflexivity|]. intro H. destruct (lateG tab' root N r);[reflexivity|].
 apply lazy_and in H. apply lazy_and. exact (conj (proj1 H) (gone_keep _ _ _ (proj2 H))).
Qed.
Theorem lineV_keep (p0 p1 p2 p0' p1' p2':passTest) : (forall k Q,p0 k Q=true -> p0' k Q=true) -> (forall k Q,p1 k Q=true -> p1' k Q=true) -> (forall k Q,p2 k Q=true -> p2' k Q=true) ->
 forall N t,lineV p0 p1 p2 tab N t=true -> lineV p0' p1' p2' tab' N t=true.
Proof.
 intros H0 H1 H2 N t H. unfold lineV in *. destruct (or_l _ _ _ _ H) as [A|A];[|destruct (or_l _ _ _ _ A) as [B|B]].
 - apply or_a. exact (line_keep _ _ _ _ N t H0 (over_keep passG N (pass_keep N)) A).
 - apply orL_keep,or_a. exact (line_keep _ _ _ _ N t H1 (over_keep liftG N (lift_keep N)) B).
 - apply orL_keep,orL_keep. exact (line_keep _ _ _ _ N t H2 (over_keep goneG N (gone_keep N)) B).
Qed.
End Keep.
Definition passN : restTest := overAll tabA passG.
Definition liftN : restTest := overAll tabA liftG.
Definition lineN : nat->anyLine->bool := lineV lin3ya3_z_xu1_pass.passM lin3ya0_z_exeb_level.bandT fullPass tabA.
Theorem lineN_line : lineSoundF lineN. Proof. exact (lineV_line _ _ _ _ (pass0 _ passM_sound) (pass1 _ band_sound) full_pass tabA_given). Qed.
(* THE INCLUSIONS *)
Lemma tab_k N r : tabK N r=true -> tabA N r=true. Proof. intro H. unfold tabA,tabOr. rewrite H. reflexivity. Qed.
Lemma tab_t N r : tableT N r=true -> tabA N r=true. Proof. intro H. unfold tabA,tabOr. destruct (tabK N r);[reflexivity|exact H]. Qed.
Lemma root_a N r : lin3ya0_z_xe5_level.rootT32 N r=true -> rootAll N r=true. Proof. intro H. unfold rootAll,rootOr. rewrite H. reflexivity. Qed.
Lemma root_b N r : rootSecond N r=true -> rootAll N r=true. Proof. intro H. unfold rootAll,rootOr. destruct (lin3ya0_z_xe5_level.rootT32 N r);[reflexivity|exact H]. Qed.
Theorem incl_any N r : lin3ya0_z_xg2_level.baseG (lin3xg2_dates.onRow lin3ya0_z_xk4_wide.rowsK) lin3ya0_z_xe5_level.rootT32 N (lin3xe1_wire.asPass r)=true -> passG tabA rootAll N r=true.
Proof.
 intro H. unfold lin3ya0_z_xg2_level.baseG in H. repeat rewrite lazy_and in H. destruct H as ((((_ & Cl) & Si) & (((Tu & Rm) & Ze) & Rt)) & Tb).
 cbn [lin3xe1_wire.asPass lS lQ slotE] in Si,Tu,Rm,Ze. unfold endZ in Si,Ze. cbn [lin3xe1_wire.asPass lS lQ] in Si,Ze. rewrite Z.add_0_r in Si,Ze.
 unfold passG,headG. repeat rewrite lazy_and. split;[split;[split;[exact Cl|split;[split;[exact Tu|exact Rm]|exact (root_a _ _ Rt)]]|split;[exact Si|exact Ze]]|exact (tab_k _ _ Tb)].
Qed.
Theorem incl_one N r : lin3ya0_z_xf3_qlevel.baseO N r=true -> passG tabA rootAll N (asLow r)=true.
Proof.
 intro H. unfold lin3ya0_z_xf3_qlevel.baseO,lin3ya0_z_xf3_qlevel.headO,lin3ya0_z_xf3_qlevel.rootsO in H. repeat rewrite lazy_and in H.
 destruct H as ((((T1 & Cl) & Si) & (((Tu & Rm) & Ze) & Oc)) & Tb). unfold asLow,isLow. rewrite T1. unfold passG,headG. repeat rewrite lazy_and.
 split;[split;[split;[exact Cl|split;[split;[exact Tu|exact Rm]|]]|split;[exact Si|exact Ze]]|].
 - apply root_b. unfold rootSecond. cbn [lin3xe1_wire.asPass lR lT lM]. rewrite T1. unfold lin3ya8_z_xt1_lnum.bandT. rewrite Oc. reflexivity.
 - apply tab_t. unfold lin3ya0_z_xf3_qlevel.tableO in Tb. unfold tableT. unfold endZ. cbn [lin3xe1_wire.asPass lS lQ]. rewrite Z.add_0_r. exact Tb.
Qed.
Theorem incl_low N r : lin3ya0_z_xf3_olevel.baseO N r=true -> passG tabLow rootThird N (asLow r)=true.
Proof.
 intro H. unfold lin3ya0_z_xf3_olevel.baseO,lin3ya0_z_xf3_olevel.headO,lin3ya0_z_xf3_olevel.rootsO,lin3ya0_z_xf3_olevel.extraO in H. repeat rewrite lazy_and in H.
 destruct H as (((((T3 & Cl) & Si) & (((Tu & Rm) & Ze) & Oc)) & (Gw & Un)) & Tb). assert (IL:isLow (lT r)=true) by (apply Nat.eqb_eq in T3;rewrite T3;reflexivity). unfold asLow. rewrite IL. unfold passG,headG. repeat rewrite lazy_and.
 split;[split;[split;[exact Cl|split;[split;[exact Tu|exact Rm]|]]|split;[exact Si|exact Ze]]|].
 - unfold rootThird. cbn [lin3xe1_wire.asPass lR lT lM]. rewrite T3,Oc. reflexivity.
 - unfold tabLow. repeat rewrite lazy_and. unfold lin3ya0_z_xf3_olevel.tableO in Tb. unfold tableT. unfold endZ. cbn [lin3xe1_wire.asPass lS lQ]. rewrite Z.add_0_r. split;[split;[exact Tb|exact Gw]|exact Un].
Qed.
Theorem incl_cross N r : lin3ya0_z_xf3_level.baseX N r=true -> passG tabCross rootThird N (asLow r)=true.
Proof.
 intro H. unfold lin3ya0_z_xf3_level.baseX,lin3ya0_z_xf3_level.rootsX in H. repeat rewrite lazy_and in H.
 destruct H as ((((La & Cl) & Si) & (((Tu & Rm) & Ze) & Oc)) & Tb). assert (T3:Nat.eqb (lT r) 3=true) by (unfold lin3xf3_level.lastT in La;repeat rewrite lazy_and in La;tauto).
 assert (IL:isLow (lT r)=true) by (apply Nat.eqb_eq in T3;rewrite T3;reflexivity). unfold asLow. rewrite IL. unfold passG,headG. repeat rewrite lazy_and.
 split;[split;[split;[exact Cl|split;[split;[exact Tu|exact Rm]|]]|split;[exact Si|exact Ze]]|].
 - unfold rootThird. cbn [lin3xe1_wire.asPass lR lT lM]. rewrite T3,Oc. destruct (lin3ya0_z_w48_c_x40_num.occT _ _);reflexivity.
 - unfold tabCross. rewrite lazy_and. split;[exact La|]. unfold lin3ya0_z_xf3_level.tableX in Tb. unfold lin3xg2_dates.onRow,endZ. cbn [lin3xe1_wire.asPass lS lQ]. rewrite Z.add_0_r. exact Tb.
Qed.
Theorem incl_rest N r : lin3ya3_z_xs4_line.restT N r=true -> passN N r=true.
Proof.
 intro H. unfold lin3ya3_z_xs4_line.restT in H. unfold passN,overAll. destruct (lin3ya0_z_xg2_level.baseG _ _ _ _) eqn:E1;[exact (orT_new _ _ _ _ (incl_any N r E1))|]. apply orT_keep.
 destruct (lin3ya0_z_xf3_olevel.baseO N r) eqn:E2;[apply orT_keep;exact (orT_new _ _ N (asLow r) (incl_low N r E2))|].
 destruct (lin3ya0_z_xf3_qlevel.baseO N r) eqn:E3;[exact (orT_new _ _ N (asLow r) (incl_one N r E3))|]. apply orT_keep. apply orT_keep. exact (incl_cross N r H).
Qed.
Lemma lift_tag r : lin3exe_level.stepL r=true -> lS r=MergeLift /\ lR r=Ordinary.
Proof. unfold lin3exe_level.stepL. destruct (lS r);try discriminate;destruct (lR r);try discriminate;intros _;split;reflexivity. Qed.
Lemma root_lift N r : lR r=Ordinary -> lin3ya0_z_ex6u_level.rootT N r=true -> rootAll N r=true.
Proof. intros E H. apply root_a. unfold lin3ya0_z_xe5_level.rootT32. unfold lin3ya0_z_ex6u_level.rootT in H. rewrite E in *. exact H. Qed.
Theorem incl_liftBase N r : lin3ya0_z_exe_level.liftBase N r=true -> lateG tabA rootAll N r=true.
Proof.
 intro H. unfold lin3ya0_z_exe_level.liftBase,lin3ya0_z_ex6u_level.rootsT in H. repeat rewrite lazy_and in H. destruct H as ((((St & Cl) & Si) & (((Tu & Rm) & Ze) & Rt)) & Tb). destruct (lift_tag r St) as (ES & ER).
 unfold lateG,headG,liftSizeT,isLift. unfold endZ in Si,Ze. rewrite ES in *. cbn [slotE] in Si. repeat rewrite lazy_and.
 split;[split;[split;[exact Cl|split;[split;[exact Tu|exact Rm]|exact (root_lift N r ER Rt)]]|repeat first [exact Si|exact Ze|reflexivity|split]]|exact (tab_t _ _ Tb)].
Qed.
Lemma last_pos N r : headG rootAll N r=true -> (1<=lQ r)%Z.
Proof. intro H. destruct (big N (head_five tabA _ _ _ H)) as (z & E). subst N. destruct (head_facts tabA rootAll z r H) as (_ & _ & _ & _ & _ & _ & _ & _ & Lq & Lt & _). clear - Lq Lt. lia. Qed.
Theorem incl_zeroBase N r : lin3ya0_z_exe_zero.zeroBase N r=true -> spentT N r=true /\ goneG tabA rootAll N r=true.
Proof.
 intro H. unfold lin3ya0_z_exe_zero.zeroBase,lin3ya0_z_exe_zero.rootsZ in H. repeat rewrite lazy_and in H. destruct H as ((((St & Cl) & Si) & (((((Tu & Rm) & Ze) & To) & Fe) & Rt)) & Tb). destruct (lift_tag r St) as (ES & ER).
 assert (Hd:headG rootAll N r=true) by (unfold headG;repeat rewrite lazy_and;split;[exact Cl|split;[split;[exact Tu|exact Rm]|exact (root_lift N r ER Rt)]]).
 split;[unfold spentT;repeat rewrite lazy_and;split;[split;[apply Z.leb_le;exact (last_pos N r Hd)|exact To]|exact Fe]|].
 unfold goneG,liftSizeT. unfold endZ in Si. rewrite ES in Si. cbn [slotE] in Si. repeat rewrite lazy_and. split;[split;[exact Hd|split;[exact Si|exact Ze]]|exact (tab_t _ _ Tb)].
Qed.
Theorem incl_lift N r : orT lin3ya0_z_exe_level.liftBase lin3ya0_z_exe_zero.zeroBase N r=true -> liftN N r=true.
Proof.
 intro H. unfold liftN,overAll. apply orT_new. unfold liftG. destruct (lateG tabA rootAll N r) eqn:E;[reflexivity|]. unfold orT in H. destruct (lin3ya0_z_exe_level.liftBase N r) eqn:E1;[pose proof (incl_liftBase N r E1) as F;rewrite E in F;discriminate F|].
 destruct (incl_zeroBase N r H) as (A & B). rewrite A,B. reflexivity.
Qed.
Theorem incl_lineT N t : lineT N t=true -> lineN N t=true.
Proof.
 intro H. unfold lineN,lineV. destruct (or_l _ _ _ _ H) as [A|A].
 - apply or_a. exact (line_keep _ _ _ _ N t (fun k Q X=>X) (incl_rest N) A).
 - apply orL_keep. apply or_a. exact (line_keep _ _ _ _ N t (fun k Q X=>X) (incl_lift N) A).
Qed.
Theorem incl_lineT2 N t : lineT2 N t=true -> lineN N t=true.
Proof. intro H. unfold lineN,lineV. apply orL_keep. apply orL_keep. exact (line_keep _ _ _ _ N t (fun k Q X=>X) (fun r X=>orT_new _ _ _ _ (proj2 (incl_zeroBase N r X))) H). Qed.
End WidthS.
