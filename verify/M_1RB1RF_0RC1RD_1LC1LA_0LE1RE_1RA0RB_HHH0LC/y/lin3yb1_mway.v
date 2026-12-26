(* lin3yb1_mway (stage lin3yb1, by hand): FROM THE LAST CALL TO THE STOP WHEN THE ROOT ROW MISSES AT ITS DATE C = 4m+12+t, any t <= 3, on the line.
   visitAt  : the last visit from the slot (gap G, fee a, word b) at date C walks to a kept row with bottom B.
   way_gen  : visitAt gives refusedAt n (C+1) ((C+1)/2) (B rows); the route of lin3xt2_line.root_lean3 (t = 3, lean), the visit a hypothesis.
   visit_high, visit_fall, visit_lean (C odd), visit_even (C even): the four visits when the price x = lx k C lies between AP and the toll; twins of lin3xu2_root.root_high, root_lean, lin3exi_root.root_leanU, lin3xt2_root.root_leanE.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3d25_window lin3e108_end lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e323_base lin3e323_land lin3e34_tr lin3e38_sz lin3e41_tow lin3e512_turn lin3e525_tick lin3e530_ledger lin3e544_head lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e665_align lin3e669_align lin3e672_lean lin3e717_cap lin3e9_unit lin3f27_fold lin3h05_origin lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3r_rules lin3s6_kd lin3w09_root lin3x03_quiet lin3x03_root lin3x03_site lin3x05_slot lin3x08_ready lin3x08_tick lin3x10_contact lin3x10_root lin3x10_mergeroot lin3x17_rootq lin3exi_walk lin3xe3_num lin3xe3_root lin3e695_drop lin3e695_band lin3e695_base lin3e695_edge lin3e716_rear lin3e271_full lin3e288_reserve lin3e257_gate lin3e672_budget.
From L3 Require lin3r13_tlaw lin3yb1_mnum lin3yb1_mslot lin3ya7_exit lin3x03_mid lin3xu2_core lin3xu2_row lin3xu2_inst lin3xu3_back lin3e776_enough lin3e774_residue lin3e772_index lin3xt2_walk lin3e659_bound lin3e664_prefix lin3e669_origin lin3e15_cross lin3e15_ucls lin3e38_fin lin3e38_win lin3e38_lvl lin3s7_blk lin3e679_cfz lin3e570_row lin3e551_read lin3xu3_num.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d25_window.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e35_kap lin3e15_ucls lin3e11_inv lin3e8_arith lin3e9_inv.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation saved := lin3e594_prefix.saved.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation intact := lin3e664_solid.intact.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation up n := (upperP (level n)).
Local Notation lx := lin3yb1_mnum.lx.
Definition visitAt (n C:nat) (G:N) (a b:option N) (B:list run->list run) : Prop := intact (low n) (seed n) C (markerAt 2 C) -> forall R,
 exists T0 z0 w Y,runsZ (up n) z0 T0=trailRuns (passGaps (low n) (seed n) C (markerAt 2 C)++[G]) (runsA (up n) a (runsB (up n) b R)) /\
  lin3e672_lean.walks (up n) (@lin3h15_e504_hist.due true (level n) C) z0 T0 w Y /\ lin3e716_rear.kept (low n) (seed n) (S C) (S C/2) Y w (B R).
Theorem way_gen n m t G a b B : 7<=level n -> level n<=16*m+43 -> t<=3 -> let C:=lin3x03_mid.cutDate m t in
 lin3h68_root.firstOverL true (level n) C -> S C<lastTurnL (level n) -> (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 lin3x03_mid.cutRow n m t=(markerAt 2 C,G,a,b) -> visitAt n C G a b B ->
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c -> exists dst,c -[tm]->* dst /\ lin3ya7_exit.refusedAt n (S C) (S C/2) (B (rowsRuns ws X)) FbN dst.
Proof.
 intros K7 HD T3 C F Late Room Er Vi FbN ws X c (T1 & post1 & Fr & Y & W2). pose proof F as (Lim & Over).
 assert (Cp:0<C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 destruct (lin3x03_root.root_quietC n m t T3 HD K7 Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 change (@lin3x03_quiet.quietRow true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) t) with (lin3x03_mid.cutRow n m t) in Far.
 change (2*(2*m+4+2)+t) with C in Far,O,So. rewrite Er in Far.
 assert (Sv:saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)) by (apply lin3h90_root.bottom_writesL;[clear - K7;lia|exact Cp]).
 assert (Old:intact (low n) (seed n) C (markerAt 2 C)) by (unfold lin3e664_solid.intact;rewrite Sv;exact So).
 pose proof (lin3x10_root.ready_any n C K7 F Late) as RR.
 destruct (Vi Old (rowsRuns ws X)) as (T0 & z0 & w & Y0 & E0 & Act & Kp).
 assert (Fr0:lin3h07_young.freeAtT n FbN T0 C z0 c3).
 { refine (lin3x03_site.free_split n FbN T1 C _ c3 _ _ Far _). rewrite E0,<-W2. unfold lin3e594_prefix.passGaps. rewrite Sv. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. reflexivity. }
 destruct (lin3x10_root.over_refusal n C (B (rowsRuns ws X)) K7 RR FbN T0 z0 c3 (lin3x03_site.date_early n C K7 Lim Over) Fr0 (ex_intro _ w (ex_intro _ Y0 (conj Act Kp)))) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
Qed.
(* THE ODD DATE *)
Local Open Scope Z_scope.
Definition pastX (P:nat) (x:Z) : Prop := AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1).
Lemma past_ap k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat -> AP (upperP k)<lx k C -> AP (upperP k)+14*Z.of_nat (upperP k)+118<=lx k C.
Proof.
 intros K F C1 Lo. pose proof (lin3yb1_mnum.lx_res k C K F C1) as Res.
 destruct (lin3e695_drop.lined_residue (lin3e257_measured.lowD k 3) (lx k C) (lin3e695_base.root_lined k K) Res Lo) as (Cl & Gt).
 change (lin3e41_tow.dP (lin3e257_measured.lowD k 3)) with (upperP k) in Cl,Gt. unfold lin3e695_band.clearDigit in Cl. cbv zeta in Cl.
 set (dl:=lin3e257_measured.lowD k 3) in *.
 set (u:=lin3e15_cross.uD (lin3e41_tow.dcl dl)) in *. set (b:=Z.of_N (lin3e15_ucls.ub (lin3e41_tow.dcl dl))) in *. set (M:=lin3e9_inv.mZ (lin3e41_tow.dh dl)) in *.
 assert (U0:0<=u) by (unfold u;vm_compute;discriminate). assert (B0:0<=b) by (unfold b;lia).
 destruct Cl as (_ & Cl). pose proof (lin3e9_inv.mZ_pos (lin3e41_tow.dh dl)) as M0. fold M in M0.
 set (v:=lx k C-b-AP (upperP k)-u) in *. assert (V0:0<v) by (unfold v;lia).
 replace (AP (upperP k)+u-(lx k C-b)) with (-v) in Cl by (unfold v;lia).
 pose proof (Z.div_mod (-v) M ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-v) M ltac:(lia)) as Bd.
 assert (Q0:-v/M<0) by (apply Z.div_lt_upper_bound;lia). assert (Q:-v/M<=-1) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ M ltac:(lia) Q) as Q2. unfold v in *. lia.
Qed.
Theorem past_slot k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat -> AP (upperP k)<lx k C<tollL (upperP k) -> lx k C<=9*scale (upperP k) -> pastX (upperP k) (lx k C).
Proof.
 intros K F C1 Pr Hi. pose proof (past_ap k C K F C1 (proj1 Pr)) as Lo. destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). split;[exact Pr|]. set (P:=upperP k) in *. set (x:=lx k C) in *.
 pose proof (proj1 Rg) as B0. pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xe3_num.toll_U (P-1)) as T1. pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U1. pose proof (lin3e108_end.AP_UKg (P-1) ltac:(lia)) as A1. rewrite U1 in T1,A1.
 pose proof (lin3xe3_num.toll_U P) as T0. pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. rewrite U0 in T0.
 pose proof (lin3s7_blk.LpN_S (P-1)) as L1. replace (S (P-1)) with P in L1 by lia.
 pose proof (lin3xe3_num.kap_small P) as K0. pose proof (lin3xe3_num.kap_small (P-1)) as K1.
 change (4^Z.of_nat P) with (scale P) in *. lia.
Qed.
Local Close Scope Z_scope.
Section Odd.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation m := (markerAt 2 C).
Local Notation x := (lx (level n) C).
Hypothesis K : 7<=k.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Lemma one_le : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Lemma half_mark : m=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1) /\ m<=C /\ S C/2=m.
Proof.
 split;[|split;[|split;[|split;[|split]]]].
 5:{ apply lin3yb1_mnum.mark_le. exact one_le. }
 5:{ exact (lin3x10_mergeroot.half_odd C Odd). }
 all:unfold lin3e259_index.markerAt;pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E;rewrite Odd in E;assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia);lia.
Qed.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma scan_past : pastX P x ->
 let a:=lin3e570_row.rowIn d r C in let rs:=saved d r C m in
 lin3xu2_row.highScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros (_ & Lo & Hi) a rs. destruct (lin3h70_root.bottom_readyL true k K) as [V Rap]. pose proof V as (D & Reg & Cap & Low). change (dP d) with P in *.
 destruct (lin3e323_land.bottom_ledger k 3 ltac:(clear - K;lia)) as (_ & _ & _ & _ & Gap). change (dP d) with P in Gap.
 destruct half_mark as (E1 & E2 & E3 & E4 & MC & _).
 pose proof (lin3x10_mergeroot.early_bounds n C K F Odd Pr) as Now. change (dP d) with P in Now.
 destruct (lin3x10_mergeroot.early_paid n C K F Odd Pr) as [Pay New].
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. split;[exact (lin3e669_align.floor_value d r (C-1) i V ltac:(clear - I E4 MC;lia))|].
   exact (Z.le_trans _ _ _ (lin3e573_order.mark_order d r (C-1) i C i D Cap ltac:(clear - I E4 MC;lia) ltac:(clear - I MC;lia) ltac:(clear;lia) (le_n _)) (proj2 (Now i ltac:(clear - I;lia)))). }
 assert (Sol:intact d r C m) by (unfold lin3e664_solid.intact,lin3e544_head.solid;eapply Forall_impl;[|exact B];intros v Hv;exact (Gap v Hv)).
 destruct (lin3e664_solid.solid_record d r C m D Sol MC) as [Last Rest]. change (dP d) with P in Last,Rest. fold a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold lin3e594_prefix.passGaps,lin3e11_inv.gapsOf. change (dP d) with P. fold rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by (clear - Gap;lia). clear. lia. }
 assert (NL:lin3e34_tr.newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lin3e525_tick.lastPaid P a rs=x) by (unfold lin3e525_tick.lastPaid;rewrite NL,trR_last;exact Last).
 assert (RL:removelast (lin3e34_tr.newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia). reflexivity. }
 split;[|exact (conj LP (conj RL New))].
 pose proof (proj1 Reg) as Big. pose proof (proj1 Pr) as X0.
 assert (AP0:(0<=AP P)%Z) by (pose proof (proj1 (lin3e672_budget.two_landings P Reg)) as T;clear - T;lia).
 assert (Land:(0<=lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x)%Z /\ LandG (dcl d) (P-1) (Z.to_N (lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x))).
 { pose proof (lin3e38_win.P2_ka k ltac:(clear - K;lia)) as Size. change (Pnx (PK k)) with P in Size.
   apply (lin3xu2_inst.high_land d x (lin3e679_cfz.bottom_wide k K));[change (dP d) with P;change (dh d) with (k+5);clear - Size Big;lia|change (dP d) with P;change (dh d) with (k+5);clear - Size Big;lia|exact (lin3yb1_mnum.lx_res k C K F one_le)|].
   split.
   - change (Z.of_N (9*N.of_nat (P-1)+108+3)<=x-tollL P+tollL (P-1))%Z. clear - Lo Big. lia.
   - change (ub (dcl d)) with 3%N. change (lin3e15_cross.uD (dcl d)) with 4%Z.
     pose proof (lin3e38_sz.AP_R P Reg) as A0. pose proof (lin3e9_inv.AP_closed (P-1) ltac:(clear - Big;lia)) as A1.
     pose proof (lin3r13_tlaw.LpN_Z (P-1)) as L1. change (dP d) with P. lia. }
 unfold lin3xu2_row.highScan. change (dP d) with P. cbv zeta. rewrite LP. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact B|]. split;[|split;[clear - X0 AP0;lia|exact Land]].
 rewrite RL. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia).
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. split;[exact (Now i ltac:(clear - I;lia))|exact (proj2 (Pay i ltac:(clear - I;lia)))].
Qed.
Lemma slot_past : pastX P x -> exists a b G,lin3xu2_core.highSlot P x a b G.
Proof.
 intro Ps. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in Scan,LP. set (rs:=saved d r C m) in *. set (a:=lin3e570_row.rowIn d r C) in *.
 destruct (lin3h70_root.bottom_readyL true k K) as [V _].
 pose proof (lin3e669_align.floor_value d r C 0 V ltac:(clear;lia)) as A0. rewrite (lin3xu3_back.value_zero d r C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xu2_row.enter_row d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by (clear - A0;lia);clear - A0;lia)) as (Bs & u & b & G & _ & _ & Sl & _).
 change (lin3e41_tow.dP d) with P in Sl. rewrite LP in Sl. exists u,b,G. exact Sl.
Qed.
Definition backB (back:nat -> Z -> N -> list run -> list run) (p:nat) (y:Z) (a b:option N) (X:list run) : list run := match a with Some g => back p y g (runsB p b X) | None => [] end.
Lemma visit_from g b back : pastX P x ->
 (forall R,let a:=lin3e570_row.rowIn d r C in let rs:=saved d r C m in
   lin3e672_lean.walks P a [(lin3e11_inv.gapsOf P rs++[sixGap P],Some g,None)] R [(lin3e11_inv.gapsOf P (removelast (lin3e34_tr.newL P a rs)),None,None)] (back P x g R)) ->
 visitAt n C (sixGap P) (Some g) b (backB back P x (Some g) b).
Proof.
 intros Ps Wk _ R. destruct (scan_past Ps) as (_ & _ & RL & New). pose proof (Wk (runsB P b R)) as W. cbv zeta in W,RL. rewrite RL in W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - destruct half_mark as (_ & _ & _ & _ & _ & ->). split;[exact New|]. reflexivity.
Qed.
Theorem visit_high i g b : k+5+S i<P -> pastX P x -> lin3xu2_core.onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 visitAt n C (sixGap P) (Some g) b (backB (fun p=>lin3xu2_row.highBack p i) P x (Some g) b).
Proof.
 intros J Ps On Fee. apply (visit_from g b (fun p=>lin3xu2_row.highBack p i) Ps). intro R. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in *.
 pose proof (lin3xu2_inst.high_low k 3 _ _ g R i ltac:(clear - K;lia) J Scan) as W. cbv zeta in W. change (dP d) with P in W. rewrite LP in W. exact (W (lin3yb1_mnum.lx_res k C K F one_le) On Fee).
Qed.
Theorem visit_fall i g b : k+5+S i<P -> pastX P x -> (512*scale P<15*lin3e772_index.chargeAt P x)%Z -> (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) ->
 visitAt n C (sixGap P) (Some g) b (backB (fun p=>lin3xu2_row.leanBack p i) P x (Some g) b).
Proof.
 intros J Ps On Fell. apply (visit_from g b (fun p=>lin3xu2_row.leanBack p i) Ps). intro R. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in *.
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R i ltac:(clear - K;lia) J Scan) as W. cbv zeta in W. change (dP d) with P in W. rewrite LP in W. exact (W (lin3yb1_mnum.lx_res k C K F one_le) On Fell).
Qed.
Local Notation Kf := (lin3e716_rear.fall (low n) (lx (level n) C)).
Lemma drop_any : lin3e675_drop.dropAt d x Kf.
Proof. exact (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k K) (lin3yb1_mnum.lx_res k C K F one_le) Pr)). Qed.
Theorem visit_lean a b : (lin3xe3_num.overrun P x<=0)%Z ->
 visitAt n C (sixGap P) a b (fun R=>trailRuns [sixGap P] (lin3exi_walk.leanRear P x Kf a b R)).
Proof.
 intros Rm Old R. destruct (lin3x10_mergeroot.early_paid n C K F Odd Pr) as [Pay New].
 destruct (lin3h70_root.bottom_readyL true k K) as [V _]. destruct half_mark as (_ & _ & _ & _ & MC & E2).
 pose proof (lin3xe3_root.big_up k K) as Big.
 pose proof (lin3exi_walk.slot_leanU d r C m _ a b R V Big MC Old Pay Pr Rm drop_any) as W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - rewrite E2. split;[exact New|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
End Odd.
(* THE EVEN DATE *)
Section Even.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation x := (lx (level n) C).
Local Notation Kf := (lin3e716_rear.fall (low n) (lx (level n) C)).
Hypothesis K : 7<=k.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis Ev : C mod 2=0.
Hypothesis C1 : 1<=C.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma drop_even : lin3e675_drop.dropAt d x Kf.
Proof. exact (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k K) (lin3yb1_mnum.lx_res k C K F C1) Pr)). Qed.
Theorem visit_even G b : (4096<=G)%N -> (KR P+tollL P<=Z.of_N G)%Z ->
 visitAt n C G None b (fun R=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G Kf None b R)).
Proof.
 intros Min Room Old R. destruct (lin3h70_root.bottom_readyL true k K) as [V Rap]. destruct (lin3x10_root.half_even C Ev) as [E1 E2].
 pose proof Pr as Pr'. pose proof drop_even as Dr. unfold lin3yb1_mnum.lx in Pr',Dr |- *. rewrite E1 in Pr',Dr,Old|-*. set (h:=C/2) in *.
 assert (UH:h<=C) by (unfold h;pose proof (Nat.Div0.mul_div_le C 2) as X;clear - X;lia).
 destruct (lin3e664_prefix.usable d r C V) as (Mw & Next & Bounds).
 assert (Eq:lin3e659_bound.wideMarker d r C=h).
 { destruct (lt_dec (lin3e659_bound.wideMarker d r C) h) as [J|J];[|unfold h in *;clear - J Mw;lia].
   pose proof (proj1 (lin3e695_edge.first_iff d r C V Rap) (or_introl J)) as W.
   change (tollL P<=valueAt d r C h)%Z in W. clear - W Pr'. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:lin3e594_pass.paidSteps d r C h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - refine (lin3x08_tick.bottom_landL true k C C i K F (le_n _) _ (Bounds i J)). unfold lin3e259_index.markerAt,h in *. pose proof (Nat.Div0.div_le_mono C (C+1) 2 ltac:(clear;lia)) as X. clear - X J. lia. }
 pose proof (lin3xt2_walk.slot_leanG d r C h _ G None b R V Min Room UH Old Paid Pr' Dr) as W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - rewrite E2. split;[exact Next|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
End Even.
