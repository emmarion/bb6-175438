(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot c7_to_e531_head d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e15_to_e17_bval
 e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e415_to_e415_join
 e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate e540_to_e559_prefix e556_to_i44_tape
 e573_to_e601_four e595_to_e595_mass e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e74_to_e96_ind e764_to_ya6_gone e768_to_ya5_kstop
 e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi ex1_to_ya1_cond ex4_to_xp0_read exi_to_xt2_walk exi_to_xx3_fit f10_to_f10_stage
 f57_to_xw7_clock f80_to_xv9_deep h90_to_h90_root h95_to_xx3_read i38_to_x03_budget x32_to_yb1_grow5 xb1_to_xy3_scan xx3_to_yb1_mslot xy4_to_xz6_num.
From L3 Require lin3xy4_cell lin3xz3_band lin3zh4_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.

Module lin3xv5_root.
(* The slots behind an occupied root at C = 1 mod 4 for a contact up to 6 * 4^P (lin3xv5_slot.slot_oneV) *)
Import lin3e259_index lin3r_rules lin3e671_law lin3e223_place lin3e35_kap.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation slots := lin3e720_land.slots.
Local Opaque rootDate upperP.
Theorem slots_v k :
 let C:=rootDate k in 6<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=6*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros C K L M X. pose proof (lin3e671_law.root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=6*4^Z.of_nat (upperP k))%Z).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 exact (lin3xv5_slot.slot_oneV k C K F L M XE).
Qed.
End lin3xv5_root.

Module lin3yb1_mway.
(* The visit lin3yc1_form.visitAt of a root row that misses at its date C, for either start mass.
   visit_high, visit_fall, visit_lean (C odd), visit_even (C even): the four visits when the price x = lx k C lies between AP and the toll. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e9_unit lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e525_tick lin3h15_base lin3e35_kap lin3e15_ucls lin3e11_inv lin3e8_arith lin3e9_inv.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation saved := lin3e594_prefix.saved.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation intact := lin3e664_solid.intact.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Local Notation up n := (upperP (level n)).
(* The odd date *)
Local Notation lx := lin3yb1_mnum.lx.
Local Notation pastX := lin3xw4_visit.landing.
Section Odd.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation m := (markerAt 2 C).
Local Notation x := (lx (level n) C).
Hypothesis K : 7<=k.
Hypothesis F : lin3h68_root.firstOverL LINE_ k C.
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
 intros (_ & Lo & Hi) a rs. destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V Rap]. pose proof V as (D & Reg & Cap & Low). change (dP d) with P in *.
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
   apply (lin3xu2_inst.high_land d x (lin3e679_cfz.bottom_wide k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))));[change (dP d) with P;change (dh d) with (k+5);clear - Size Big;lia|change (dP d) with P;change (dh d) with (k+5);clear - Size Big;lia|exact (lin3yb1_mnum.lx_res k C K F one_le)|].
   split.
   - change (Z.of_N (9*N.of_nat (P-1)+108+3)<=x-tollL P+tollL (P-1))%Z. clear - Lo Big. lia.
   - change (ub (dcl d)) with 3%N. change (lin3e15_cross.uD (dcl d)) with 4%Z.
     pose proof (lin3e9_inv.AP_closed (P-1) ltac:(clear - Big;lia)) as A1.
     pose proof (lin3r13_tlaw.LpN_Z (P-1)) as L1. change (dP d) with P. lia. }
 unfold lin3xu2_row.highScan. change (dP d) with P. cbv zeta. rewrite LP. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact B|]. split;[|split;[clear - X0 AP0;lia|exact Land]].
 rewrite RL. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia).
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. split;[exact (Now i ltac:(clear - I;lia))|exact (proj2 (Pay i ltac:(clear - I;lia)))].
Qed.
Lemma slot_past : pastX P x -> exists a b G,lin3xu2_core.highSlot P x a b G.
Proof.
 intro Ps. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in Scan,LP. set (rs:=saved d r C m) in *. set (a:=lin3e570_row.rowIn d r C) in *.
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V _].
 pose proof (lin3e669_align.floor_value d r C 0 V ltac:(clear;lia)) as A0. rewrite (lin3xu3_back.value_zero d r C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xu2_row.enter_row d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by (clear - A0;lia);clear - A0;lia)) as (Bs & u & b & G & _ & _ & Sl & _).
 change (lin3e41_tow.dP d) with P in Sl. rewrite LP in Sl. exists u,b,G. exact Sl.
Qed.
Definition backB (back:nat -> Z -> N -> list run -> list run) (p:nat) (y:Z) (a b:option N) (X:list run) : list run := match a with Some g => back p y g (runsB p b X) | None => [] end.
Lemma visit_from g b back : pastX P x ->
 (forall R,let a:=lin3e570_row.rowIn d r C in let rs:=saved d r C m in
   lin3e672_lean.walks P a [(lin3e11_inv.gapsOf P rs++[sixGap P],Some g,None)] R [(lin3e11_inv.gapsOf P (removelast (lin3e34_tr.newL P a rs)),None,None)] (back P x g R)) ->
 lin3yc1_form.visitAt n C (sixGap P) (Some g) b (backB back P x (Some g) b).
Proof.
 intros Ps Wk _ R. destruct (scan_past Ps) as (_ & _ & RL & New). pose proof (Wk (runsB P b R)) as W. cbv zeta in W,RL. rewrite RL in W.
 rewrite (lin3h70_root.bottom_cashL LINE_ k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - destruct half_mark as (_ & _ & _ & _ & _ & ->). split;[exact New|]. reflexivity.
Qed.
Theorem visit_high i g b : k+5+S i<P -> pastX P x -> lin3xu2_core.onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 lin3yc1_form.visitAt n C (sixGap P) (Some g) b (backB (fun p=>lin3xu2_row.highBack p i) P x (Some g) b).
Proof.
 intros J Ps On Fee. apply (visit_from g b (fun p=>lin3xu2_row.highBack p i) Ps). intro R. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in *.
 pose proof (lin3xu2_inst.high_low k 3 _ _ g R i ltac:(clear - K;lia) J Scan) as W. cbv zeta in W. change (dP d) with P in W. rewrite LP in W. exact (W (lin3yb1_mnum.lx_res k C K F one_le) On Fee).
Qed.
Theorem visit_fall i g b : k+5+S i<P -> pastX P x -> (512*scale P<15*lin3e772_index.chargeAt P x)%Z -> (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) ->
 lin3yc1_form.visitAt n C (sixGap P) (Some g) b (backB (fun p=>lin3xu2_row.leanBack p i) P x (Some g) b).
Proof.
 intros J Ps On Fell. apply (visit_from g b (fun p=>lin3xu2_row.leanBack p i) Ps). intro R. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in *.
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R i ltac:(clear - K;lia) J Scan) as W. cbv zeta in W. change (dP d) with P in W. rewrite LP in W. exact (W (lin3yb1_mnum.lx_res k C K F one_le) On Fell).
Qed.
Local Notation Kf := (lin3e716_rear.fall (low n) (lx (level n) C)).
Lemma drop_any : lin3e675_drop.dropAt d x Kf.
Proof. exact (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) (lin3yb1_mnum.lx_res k C K F one_le) Pr)). Qed.
Theorem visit_lean a b : (lin3xe3_num.overrun P x<=0)%Z ->
 lin3yc1_form.visitAt n C (sixGap P) a b (fun R=>trailRuns [sixGap P] (lin3exi_walk.leanRear P x Kf a b R)).
Proof.
 intros Rm Old R. destruct (lin3x10_mergeroot.early_paid n C K F Odd Pr) as [Pay New].
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V _]. destruct half_mark as (_ & _ & _ & _ & MC & E2).
 pose proof (lin3xe3_root.big_up k (PeanoNat.Nat.lt_le_incl _ _ K)) as Big.
 pose proof (lin3exi_walk.slot_leanU d r C m _ a b R V Big MC Old Pay Pr Rm drop_any) as W.
 rewrite (lin3h70_root.bottom_cashL LINE_ k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - rewrite E2. split;[exact New|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
End Odd.
(* The even date *)
Section Even.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation x := (lx (level n) C).
Local Notation Kf := (lin3e716_rear.fall (low n) (lx (level n) C)).
Hypothesis K : 7<=k.
Hypothesis F : lin3h68_root.firstOverL LINE_ k C.
Hypothesis Ev : C mod 2=0.
Hypothesis C1 : 1<=C.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma drop_even : lin3e675_drop.dropAt d x Kf.
Proof. exact (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) (lin3yb1_mnum.lx_res k C K F C1) Pr)). Qed.
Theorem visit_even G b : (4096<=G)%N -> (KR P+tollL P<=Z.of_N G)%Z ->
 lin3yc1_form.visitAt n C G None b (fun R=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G Kf None b R)).
Proof.
 intros Min Room Old R. destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V Rap]. destruct (lin3x10_root.half_even C Ev) as [E1 E2].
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
   - refine (lin3x08_tick.bottom_landL LINE_ k C C i K F (le_n _) _ (Bounds i J)). unfold lin3e259_index.markerAt,h in *. pose proof (Nat.Div0.div_le_mono C (C+1) 2 ltac:(clear;lia)) as X. clear - X J. lia. }
 pose proof (lin3xt2_walk.slot_leanG d r C h _ G None b R V Min Room UH Old Paid Pr' Dr) as W.
 rewrite (lin3h70_root.bottom_cashL LINE_ k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - rewrite E2. split;[exact Next|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
End Even.
End Mass.
End lin3yb1_mway.

Module lin3yb1_mread.
(* Reading the tape a missed contact leaves under the root row, the price x and the slot (gap G, fee a, word b) as variables.
   Each is a lin3xv7_root.readP h mg P B f g, h the head digit, mg the margin. read_high (strips, x <= 9 X), read_fall (15 A >
   512 X), read_lean (867 X <= 100 x, x + 8 LpN f <= toll) for oddSlot; read_even for evenSlot. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e20_zone lin3e35_kap lin3e223_place lin3e525_tick lin3e714_train lin3b1_jump lin3e9_inv lin3e227_upper
 lin3e774_residue lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR LpN.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation evenSlot := lin3yb1_mslot.evenSlot.
Local Notation backB := lin3yb1_mway.backB.
Local Opaque upperP.
Section Digit.
Variables (h : nat) (mg : Z).
Hypothesis H1 : h<=1.
Hypothesis R0 : lin3f10_guard.rOK mg.
Hypothesis R1 : lin3f10_guard.rOK (mg+1).
Local Notation readAt := (lin3xv7_root.readP h mg).
Section Odd.
Variables (k f:nat) (x:Z) (a b:option N).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Ch : lin3e39_sz.ChSz P.
Hypothesis M4 : P mod 4=0.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Res : (x mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Sa : oddSlot P a b.
Lemma fam_x : lin3xu9_cast.fam lin3e774_land.good P (k+5) x.
Proof. clear H1. pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W. exact (lin3xu9_cast.fam_windowed P (k+5) x W). Qed.
Lemma slot_end : exists g,a=Some g /\ lin3xv7_root.oddEnd P g b.
Proof. destruct Sa as [(g & Ea & Eb & Fe & _)|(v1 & v2 & gf & Ea & Eb & Yb & Zb & Pr & _)];rewrite Eb;eexists;(split;[exact Ea|]);[exact Fe|exact (ex_intro _ v1 (ex_intro _ v2 (conj eq_refl (conj Yb (conj Zb Pr)))))]. Qed.
Theorem read_high i : (exists a b G,highSlot P x a b G) -> k+5+S i<P -> S i+f<=P -> onStrip P (S i) x ->
 readAt P (backB (fun p=>highBack p i) P x a b) (lin3xv7_root.endF b) (lin3xv7_root.endG h P b) /\ P+3<=lin3xv7_root.endG h P b<=4*P+13.
Proof.
 clear X0. intros Sl J J2 On. split;[|unfold lin3xv7_root.endG;destruct b;lia]. destruct slot_end as (g & Ea & E). rewrite Ea.
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 refine (lin3xz3_deep.deep_slot P f (k+5) i x Rg Ch M4 X3 ltac:(lia) J J2 Fo W Sl On h mg g b H1 R0 R1 _).
 destruct (lin3xv7_root.end_fit P g b Rg E) as ((_ & Fu) & Se). split;[exact Fu|]. destruct b as [gf|].
 - destruct E as (v1 & v2 & -> & Yb & Zb & _). split;[|exact (proj2 Se)].
   exact (lin3xz3_deep.room_zero P f (k+5) i x Rg Ch M4 X3 ltac:(lia) J J2 Fo W Sl On v1 v2 (lin3e42_fast.regA_PL k 1 ltac:(lia)) Yb Zb).
 - destruct E as ((Fl & _) & Fr).
   exact (lin3xz3_deep.room_two P f (k+5) i x Rg Ch M4 X3 ltac:(lia) J J2 Fo W Sl On g Fl Fu Fr).
Qed.
Section Fall.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis J : k+5+(P-f)<P.
Hypothesis Hi : (512*scale P<15*lin3e772_index.chargeAt P x)%Z.
Hypothesis X9 : (x<=9*scale P)%Z.
Hypothesis Deep : lin3xx3_deep.deepFall P f x.
Theorem fall_numbers : let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) x in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T.
Proof.
 clear H1. destruct Sl as (a0 & b0 & G & Sl0). exact (lin3xx3_deep.deep_numbers P f (k+5) x a0 b0 G Fo Rg M4 ltac:(lia) J fam_x Sl0 Hi (conj X0 X9) Deep).
Qed.
Theorem read_fall : readAt P (backB (fun p=>leanBack p (P-f-1)) P x a b) (lin3xx3_fall.tailF b) (lin3xx3_fall.tailG h P b) /\ P+3<=lin3xx3_fall.tailG h P b<=4*P+13.
Proof.
 split;[|unfold lin3xx3_fall.tailG;destruct b;lia]. destruct slot_end as (g & Ea & E). rewrite Ea. destruct (lin3xx3_fall.end_floor _ _ _ _ Fo Rg E) as (Fe & Se).
 exact (lin3xx3_fall.fall_read h P f mg g b H1 Rg Ch Fo R0 R1 Fe Se x fall_numbers).
Qed.
End Fall.
Section Lean.
Variable j : nat.
Hypothesis Lo : (867*scale P<=100*x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis Kb : 1<=j<P.
Hypothesis Dk : (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-x))%Z.
Theorem read_lean : readAt P (fun R=>trailRuns [sixGap P] (lin3exi_walk.leanRear P x j a b R)) (lin3xx3_fall.tailF b) (lin3xx3_fall.tailG h P b) /\ P+3<=lin3xx3_fall.tailG h P b<=4*P+13.
Proof.
 split;[|unfold lin3xx3_fall.tailG;destruct b;lia]. destruct slot_end as (g & Ea & E). rewrite Ea. destruct (lin3xx3_fall.end_floor _ _ _ _ Fo Rg E) as (Fe & Se).
 exact (lin3xx3_fall.lean_read h P f mg g b j x H1 Rg Ch Fo R0 R1 Fe Se Lo Hi Kb Dk).
Qed.
End Lean.
End Odd.
(* The even date *)
Section Even.
Variables (k f:nat) (x:Z) (G:N) (b:option N) (j:nat).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Sa : evenSlot P G b.
Hypothesis Lo : (AP P<x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis Kb : 1<=j<P.
Hypothesis Dk : (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-x))%Z.
Definition evenF : lin3f27_link.front := match b with None => FV | Some _ => F1 end.
Theorem read_even : readAt P (fun R=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G j None b R)) evenF (lin3xv4_read.growH h P None b) /\ P+3<=lin3xv4_read.growH h P None b<=4*P+13.
Proof.
 pose proof (proj1 Rg) as Big. split;[|unfold lin3xv4_read.growH;destruct b;lia]. intros y s Y Lim Fr. destruct Sa as (_ & G1 & G2 & Wd).
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.AP_R _ Rg) as A2. pose proof (lin3e38_sz.n_A _ Rg) as N1. pose proof (lin3e38_sz.A_big _ Rg) as A3.
 assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact U1.
 assert (N2:(3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z) by lia. assert (N5:(4^Z.of_nat P<=KR P)%Z) by lia.
 pose proof (lin3xv4_read.rest_big P x G Big N2 ltac:(clear - Hi;lia) N5 G1 G2) as Gg.
 assert (Rd:exists v,(0<=v<=lin3e93_sweep.p4 P)%Z /\ (forall z,z<=limit P -> (lin3e111_marg.BQ z<=v)%Z) /\ Forall (fun g=>(v<=Z.of_N g<=64*lin3e93_sweep.p4 (Pnx P))%Z) (lin3exi_bottom.leadU P j x) /\ (v<=Z.of_N G-4*(tollL P-x)-12<=64*lin3e93_sweep.p4 (Pnx P))%Z).
 { destruct (Z_le_gt_dec (100*x) (1066*4^Z.of_nat P)) as [H|H].
   - destruct (lin3xv4_read.low_facts P j x Big N2 H Kb Dk) as (F1' & F2 & F3). exact (ex_intro _ _ (conj F1' (conj F2 (conj F3 Gg)))).
   - destruct (lin3xx4_read.floor_facts P f j x Fo Rg ltac:(clear - H A3;lia) Hi Kb Dk) as (F1' & F2 & F3). exact (ex_intro _ _ (conj F1' (conj F2 (conj F3 (lin3xx4_read.rest_low P f x Fo Big G Gg))))). }
 destruct Rd as (v & F1' & F2 & F3 & F4).
 destruct (lin3xv4_read.read_slot h P j x G v H1 Big Kb F1' F2 F3 F4 mg None b y s R0 R1 ltac:(destruct b;exact Wd) Y ltac:(lia) Fr) as (o & l & e & Run & M & D).
 exists o,l,e. split;[exact Run|]. split;[unfold evenF;destruct b;exact M|exact D].
Qed.
End Even.
End Digit.
End Mass.
End lin3yb1_mread.

Module lin3yc1_miss.
(* The missed toll at the root date C, AP < x < toll, C even or odd, for either start mass and either head digit: the root has the form lin3yc1_form.rootForm.
   odd_law  : the strips up to P - ff k (visit_high), the fall (15 A > 512 X), the lean rear (x > 9 X); the thin sets between them are empty by the 2-adic
              bounds for an arbitrary marker, lin3xz3_adic.value_adicAt.
   even_law : the lean visit from an even slot, every x.      miss_form : both. *)
Import lin3r_rules lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place.
Local Notation scale := lin3e774_residue.scale.
Definition ff k := lin3xz3_adic.floorR k 0.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due LINE_ k 0).
Local Notation rootForm := lin3yc1_form.rootForm.
Local Opaque lin3e573_order.valueAt lin3e227_upper.tollL lin3e9_unit.AP upperP.
Section Miss.
Variables (h : nat) (mg : Z).
Hypothesis H1 : h<=1.
Hypothesis Ok0 : lin3f10_guard.rOK mg.
Hypothesis Ok1 : lin3f10_guard.rOK (mg+1).
Variables (n m t C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Local Notation x := (lx (level n) C).
Local Notation X := (scale P).
Hypothesis Day : lin3yc1_form.rootDay n m t C.
Lemma k7 : 7<=k. Proof. exact (proj1 Day). Qed.
Lemma over : lin3h68_root.firstOverL LINE_ k C. Proof. exact (proj1 (proj2 Day)). Qed.
Lemma big : 2*(8*k+64)<=C. Proof. exact (proj1 (proj2 (proj2 Day))). Qed.
Lemma cz : C=4*m+12+t /\ t<=3. Proof. exact (proj2 (proj2 (proj2 Day))). Qed.
Lemma c1 : 1<=C. Proof. pose proof big. lia. Qed.
Lemma root_adic : lin3xz3_num.adicAt P (ff k) x.
Proof.
 pose proof k7 as K. pose proof big as B.
 refine (lin3xz3_adic.value_adicAt k 0 0 ltac:(lia) ltac:(lia) ltac:(lia) (d0 k) (r0 k) C (markerAt 2 C)
   (lin3xx0_contact.t1 k ltac:(lia)) eq_refl eq_refl eq_refl (lin3yb1_mnum.mark_le C c1) _).
 rewrite (lin3yb1_mnum.mark_gap C c1). change (2^Z.of_nat 0)%Z with 1%Z.
 pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia.
Qed.
Lemma unpaid_gap : (x<tollL P)%Z -> (x+8*Z.of_N (LpN (ff k))<=tollL P)%Z.
Proof.
 exact (lin3xz3_num.toll_gap P (ff k) x root_adic _ (lin3h78_wide.toll_form P (proj1 (lin3yb1_mnum.lx_nums k C k7 over c1)))).
Qed.
Lemma lim q : q<C -> @lin3h17_e546_gate.rootLimit LINE_ k q. Proof. exact (proj1 over q). Qed.
(* The odd date *)
Section Odd.
Hypothesis Odd : C mod 2=1.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma odd_row : exists g b,lin3x03_quiet.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,Some g,b) /\ lin3yb1_mslot.oddSlot P (Some g) b /\ lin3e776_enough.enoughSlot P g.
Proof.
 destruct cz as (E & T). pose proof (Nat.div_mod_eq C 2) as D.
 assert (H:exists a b,lin3x03_quiet.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,a,b) /\ lin3yb1_mslot.oddSlot P a b).
 { assert (T13:t=1 \/ t=3) by lia. destruct T13 as [T1|T3];rewrite E.
   - rewrite T1. replace (4*m+12+1) with (4*m+13) by lia. destruct (lin3yb1_mslot.slot_one n m k7 (fun q H=>lim q ltac:(lia))) as (a & b & R & S & _). exists a,b. split;assumption.
   - rewrite T3. replace (4*m+12+3) with (4*m+15) by lia. destruct (lin3yb1_mslot.slot_three n m k7 (fun q H=>lim q ltac:(lia))) as (a & b & R & S & _). exists a,b. split;assumption. }
 destruct H as (a & b & R & Sl). pose proof Sl as Sl'. destruct Sl' as [(g & Ea & _ & _ & En)|(v1 & v2 & gf & Ea & _ & _ & _ & _ & En)];rewrite Ea in R,Sl;eexists;exists b;exact (conj R (conj Sl En)).
Qed.
Lemma odd_prices : forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z.
Proof.
 intros j J. pose proof (lin3x10_mergeroot.half_odd C Odd) as E. exact (proj2 (lin3x10_mergeroot.early_bounds n C k7 over Odd Pr j ltac:(rewrite <-E;exact J))).
Qed.
Theorem odd_law : rootForm h mg n m t C.
Proof.
 pose proof k7 as K. destruct (lin3yb1_mnum.lx_nums k C K over c1) as (Rg & Ch & M4 & X3 & X0). pose proof (lin3yb1_mnum.lx_res k C K over c1) as Res.
 pose proof root_adic as Ad. pose proof (proj1 Ad) as Fo. set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff,lin3xz3_adic.floorR;(clear - K;lia)).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);(clear - F2 H X0 X3 f;lia)).
 destruct odd_row as (g & b & Er & Sa & En).
 destruct (Z_le_gt_dec x (9*X)) as [H9|H9].
 - pose proof (lin3h78_wide.ap_form P Rg) as A. pose proof (lin3xz3_num.sliver_empty P f x Ad) as N.
   change (4^Z.of_nat P)%Z with X in *.
   assert (Ov:(8*X+11*Z.of_nat P+95<=x)%Z) by lia.
   pose proof (lin3xw4_row.landing_of P x Rg Ov ltac:(change (4^Z.of_nat P)%Z with X;lia)) as Ps.
   pose proof (lin3yb1_mway.slot_past n C K over Odd Pr Ps) as Sl.
   destruct (Z_le_gt_dec (15*charge P x) (512*X)) as [H|H].
   + destruct (lin3xz3_band.strip_of P f x Rg Ad Ov H) as (J2 & On).
     set (i:=lin3xz3_band.pick P x (P-f-1)) in *. assert (J1:k+5+S i<P) by lia.
     destruct (lin3yb1_mread.read_high h mg H1 Ok0 Ok1 k f x (Some g) b K Rg Ch M4 X3 Res Fo Sa i Sl J1 J2 On) as (Rd & Gr).
     exact (lin3yc1_form.form_from h mg n m t C _ _ _ _ _ _ Er (lin3yb1_mway.visit_high n C K over Odd Pr i g b J1 Ps On En) Rd Gr odd_prices).
   + assert (J:k+5+(P-f)<P) by (clear - H2f Hf K X0 X3 f;lia). assert (J1:k+5+S (P-f-1)<P) by (clear - H2f Hf K X0 X3 f;lia).
     pose proof (lin3xz3_band.falls_of P f (k+5) x Ad Rg M4 ltac:(lia) Hf
       (lin3yb1_mread.fam_x k x K M4 Res) Sl (conj X0 H9) (Z.gt_lt _ _ H)) as Dy.
     destruct (lin3yb1_mread.read_fall h mg H1 Ok0 Ok1 k f x (Some g) b K Rg Ch M4 X0 Res Fo Sa Sl J (Z.gt_lt _ _ H) H9 Dy) as (Rd & Gr).
     pose proof (lin3yb1_mread.fall_numbers k f x K Rg M4 X0 Res Fo Sl J (Z.gt_lt _ _ H) H9 Dy) as Nm.
     refine (lin3yc1_form.form_from h mg n m t C _ _ _ _ _ _ Er (lin3yb1_mway.visit_fall n C K over Odd Pr (P-f-1) g b J1 Ps (Z.gt_lt _ _ H) _) Rd Gr odd_prices).
     destruct (lin3xu2_core.cascadeH P (P-f-1) x) as [ws [[[q n0] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
 - pose proof (unpaid_gap (proj2 Pr)) as H.
   pose proof (lin3yb1_mway.drop_any n C K over Odd Pr) as (Kb & Dk & _). change (dP (d0 k)) with P in Kb,Dk.
   assert (Lo:(867*X<=100*x)%Z) by (clear - H9 X0 X3;lia).
   destruct (lin3yb1_mread.read_lean h mg H1 Ok0 Ok1 k f x (Some g) b K Rg Ch M4 Fo Sa _ Lo H Kb Dk) as (Rd & Gr).
   assert (Ov:(lin3xe3_num.overrun P x<=0)%Z).
   { unfold lin3xe3_num.overrun. rewrite lin3xe3_num.six_val. pose proof (lin3e38_sz.UK_R P Rg) as TE. assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
     pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *. clear - Bg Gr H9 LA TE' X3;lia. }
   exact (lin3yc1_form.form_from h mg n m t C _ _ _ _ _ _ Er (lin3yb1_mway.visit_lean n C K over Odd Pr (Some g) b Ov) Rd Gr odd_prices).
Qed.
End Odd.
(* The even date *)
Section Even.
Hypothesis Ev : C mod 2=0.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma even_row : exists G b,lin3x03_quiet.cutRow n m t=(markerAt 2 C,G,None,b) /\ lin3yb1_mslot.evenSlot P G b.
Proof.
 destruct cz as (E & T). pose proof (Nat.div_mod_eq C 2) as D. assert (T02:t=0 \/ t=2) by lia. destruct T02 as [T0|T2];rewrite E.
 - rewrite T0. replace (4*m+12+0) with (4*m+12) by lia. destruct (lin3yb1_mslot.slot_zero n m k7 (fun q H=>lim q ltac:(lia))) as (G & b & R & S & _). exists G,b. split;assumption.
 - rewrite T2. replace (4*m+12+2) with (4*m+14) by lia. destruct (lin3yb1_mslot.slot_two n m k7 (fun q H=>lim q ltac:(lia))) as (G & b & R & S & _). exists G,b. split;assumption.
Qed.
Lemma even_prices : forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z.
Proof.
 intros j J. destruct (lin3h70_root.bottom_readyL LINE_ k ((PeanoNat.Nat.le_trans 5 7 _ ltac:(lia) k7))) as [V Rap]. destruct (lin3x10_root.half_even C Ev) as [E1 E2]. rewrite E2 in J.
 destruct (lin3e664_prefix.usable (d0 k) (r0 k) C V) as (Mw & _ & Bounds).
 assert (Eq:lin3e659_bound.wideMarker (d0 k) (r0 k) C=C/2).
 { destruct (lt_dec (lin3e659_bound.wideMarker (d0 k) (r0 k) C) (C/2)) as [H|H];[exfalso|lia].
   pose proof (proj1 (lin3e695_edge.first_iff (d0 k) (r0 k) C V Rap) (or_introl H)) as W. pose proof (proj2 Pr) as W2. unfold lin3yb1_mnum.lx in W2. rewrite E1 in W2.
   change (tollL P<=lin3e573_order.valueAt (d0 k) (r0 k) C (C/2))%Z in W. lia. }
 rewrite Eq in Bounds. exact (proj2 (Bounds j J)).
Qed.
Theorem even_law : rootForm h mg n m t C.
Proof.
 pose proof k7 as K. destruct (lin3yb1_mnum.lx_nums k C K over c1) as (Rg & _). pose proof root_adic as Ad. pose proof (proj1 Ad) as Fo. set (f:=ff k) in *.
 destruct even_row as (G & b & Er & Sa).
 pose proof (unpaid_gap (proj2 Pr)) as H.
 pose proof (lin3yb1_mway.drop_even n C K over c1 Pr) as (Kb & Dk & _). change (dP (d0 k)) with P in Kb,Dk.
 destruct (lin3yb1_mread.read_even h mg H1 Ok0 Ok1 k f x G b _ K Rg Fo Sa (proj1 Pr) H Kb Dk) as (Rd & Gr).
 exact (lin3yc1_form.form_from h mg n m t C _ _ _ _ _ _ Er (lin3yb1_mway.visit_even n C K over Ev c1 Pr G b (proj1 Sa) (proj1 (proj2 Sa))) Rd Gr even_prices).
Qed.
End Even.
Theorem miss_form : (AP P<x<tollL P)%Z -> rootForm h mg n m t C.
Proof.
 intro Pr. destruct (Nat.eq_dec (C mod 2) 1) as [O|O];[exact (odd_law O Pr)|]. apply even_law;[|exact Pr]. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia.
Qed.
End Miss.
End Mass.
End lin3yc1_miss.

Module lin3xx9_root.
(* The line's root whose climber pays only at the extra marker: C odd, no payment on the old markers, toll <= price of marker j = (C+1)/2 at date C. One climb past all j markers, one paid unit put under them, the root row starts at S C with j markers.
   extra_end    : the paid unit's rest is in the reader's range at every size (two-adic distance of the price from the toll, as for a row's own markers)
   extra_form   : installing the paid unit and reading it with paid_near give the common root form. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation intact := lin3e664_solid.intact.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Definition extraAt (n C:nat) : Prop :=
 lin3h68_root.firstOverL true (level n) C /\ C mod 2=1 /\ ~lin3h68_root.rootFirstL true (level n) C /\
 (tollL (upn n)<=valueAt (d0 n) (r0 n) C (markerAt 2 C))%Z.
Section Marks.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Local Notation j := (markerAt 2 C).
Hypothesis K : 7<=k.
Hypothesis E : extraAt n C.
Lemma ov : lin3h68_root.firstOverL true k C. Proof. exact (proj1 E). Qed.
Lemma mark_half : j=S (C/2) /\ C=2*(C/2)+1 /\ S C/2=j.
Proof.
 pose proof (proj1 (proj2 E)) as O. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite O in D.
 assert (A:(C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique (C+1) 2 (S (C/2)) 0);lia).
 unfold lin3e259_index.markerAt. split;[exact A|]. split;[exact D|]. rewrite <-Nat.add_1_r. reflexivity.
Qed.
Lemma low_at : (valueAt (d0 n) (r0 n) C (C/2)<=AP P)%Z.
Proof.
 pose proof (proj1 (proj2 E)) as O. pose proof (proj1 (proj2 (proj2 E))) as N. apply Z.nlt_ge. intro H. apply N. right. split;[exact O|exact H].
Qed.
Lemma low_all i : i<j -> (valueAt (d0 n) (r0 n) C i<=AP P)%Z.
Proof.
 intro I. destruct mark_half as (J & Cc & _). destruct (lin3h70_root.bottom_readyL true k (ltac:(clear - K;lia))) as [V _]. pose proof V as (D & _ & Cap & _).
 exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 n) (r0 n) C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) low_at).
Qed.
Lemma floors i : i<=C -> (dlo (d0 n)<=valueAt (d0 n) (r0 n) C i)%Z.
Proof. intro I. exact (lin3e669_align.floor_value _ _ C i (proj1 (lin3h70_root.bottom_readyL true k (ltac:(clear - K;lia)))) I). Qed.
Lemma marks_ok : intact (d0 n) (r0 n) (S C) j /\ lin3e594_pass.paidSteps (d0 n) (r0 n) C j.
Proof.
 destruct mark_half as (J & Cc & _). destruct (lin3h70_root.bottom_readyL true k (ltac:(clear - K;lia))) as [V _]. pose proof V as (D & _).
 assert (Of:forall i,i<j -> (dlo (d0 n)<=valueAt (d0 n) (r0 n) C i<=AP (dP (d0 n)))%Z).
 { intros i I. exact (conj (floors i ltac:(lia)) (low_all i I)). }
 split.
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   exact (proj2 (proj2 (proj2 (proj2 (lin3e323_land.bottom_ledger k 3 ltac:(lia))))) _ (Of i ltac:(lia))).
 - intros i I. split.
   + exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Of i I))).
   + exact (lin3x08_tick.bottom_landL true k C C i K ov (le_n _) ltac:(lia) (Of i I)).
Qed.
End Marks.
Section End_.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Hypothesis K : 7<=k.
Hypothesis E : extraAt n C.
Hypothesis Big : 2*(8*k+64)<=C.
Theorem extra_end y : y<=limit P -> lin3e717_paid.endBounds P y (Z.to_N (valueAt (d0 n) (r0 n) C (markerAt 2 C)-tollL P)).
Proof.
 intro Y. destruct (mark_half n C K E) as (J & Cc & _). set (j:=markerAt 2 C) in *. set (x:=valueAt (d0 n) (r0 n) C j).
 pose proof (proj2 (proj2 (proj2 E))) as T. fold j x in T.
 pose proof (lin3xb4_cap.plain_rootL k ltac:(clear - K;lia)) as Pl. destruct (lin3h70_root.bottom_readyL true k (ltac:(clear - K;lia))) as [V Rap]. pose proof V as (D & _).
 destruct (lin3f62_scale.exponent_room k (ltac:(clear - K;lia))) as [Cap _].
 assert (Dv:(4|dlam (d0 n))%Z) by (exists 17079353344%Z;reflexivity).
 assert (Ap:8*k+64<=P) by (change P with (lin3e38_lvl.PL k 1);cbn [lin3e38_lvl.PL];unfold Pnx,lin3e35_kap.PK,lin3e35_kap.PbK in *;lia).
 destruct (lin3e726_digits.clock_digits (d0 n) (r0 n) (lin3e38_k2.c2z k) (lin3e35_kap.PbK k) j (8*k+64) C D Dv
   (fun t H=>lin3h95_scale.root_residue k t ltac:(lia) H) ltac:(lia) Cap) as [w W]. fold x in W.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as L. change (lin3e38_sz.RegSz P) in L.
 destruct (lin3e39_inst.pow4_div (8*k+64) P Ap) as [b Bq]. pose proof (lin3e38_sz.L_A P L) as G.
 assert (Sc:(192*lin3e111_marg.BQ y+Z.abs (9*Z.of_nat P+20+3*lin3e38_k2.c2z k)<=4^Z.of_nat (8*k+64))%Z) by exact (lin3h95_scale.root_scale_ok k (lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)) y Y).
 assert (Cl:(64*lin3e111_marg.BQ y<=x-tollL P)%Z).
 { unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. set (M:=(4^Z.of_nat (8*k+64))%Z) in *.
   assert (E1:(3*(8*Z.of_N (lin3b1_jump.LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*lin3e38_k2.c2z k))%Z) by lia.
   set (z:=(32*b-3*w)%Z) in *. assert (M0:(0<=M)%Z) by (unfold M;apply Z.pow_nonneg;clear;lia).
   destruct (Z_lt_ge_dec z 0) as [Zn|Zn].
   - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
   - pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia. }
 apply lin3e717_paid.end_form.
 - pose proof (lin3e717_cap.mark_across (d0 n) (r0 n) C (C/2) D ltac:(lia)) as Ma. rewrite <-J in Ma. fold x in Ma.
   pose proof (low_at n C E) as La. pose proof (lin3e669_align.floor_value _ _ (C-1) (C/2) V ltac:(lia)) as Fl. pose proof (proj1 (proj2 (proj2 (proj2 D)))) as D0.
   rewrite (lin3e38_sz.AP_R _ L) in La. unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. rewrite lin3e93_sweep.p4_eq. lia.
 - pose proof (lin3e725_tag.plain_digit _ _ C j Pl ltac:(lia)) as Dg. fold x in Dg. pose proof (lin3e717_paid.toll_digit k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as F. lia.
Qed.
End End_.
(* At the extra marker a paid unit is installed before the old slot. *)
Theorem extra_form n m t C : @lin3yc1_form.rootDay true n m t C -> extraAt n C -> @lin3yc1_form.rootForm true 1 9 n m t C.
Proof.
 intros Day E. pose proof Day as (K & F & Big & Ec & T3).
 pose proof (proj1 (proj2 E)) as O. pose proof (Nat.div_mod_eq C 2) as D.
 assert (T:t=1 \/ t=3) by lia.
 destruct (lin3yc1_miss.odd_row 1 (le_n 1) n m t C Day O) as (g & b & Er & _).
 set (v:=lin3x03_mid.cutRow n m t).
 assert (Sl:exists f,lin3i42_link.botOKG (upn n) (lin3f27_link.FE,3) v /\ lin3x07_lend.frontV v=(f,3)).
 { unfold v. destruct T as [->| ->];eexists;[apply (@lin3x32_rootp.root_slot true n m ltac:(clear - K;lia))|apply (@lin3x17_rootq.root_slot true n m ltac:(clear - K;lia))];intros Q H;apply (proj1 F);lia. }
 destruct Sl as (f & Sl & Fr).
 pose proof (proj1 (lin3e38_lvl.regPL (level n) 1 ltac:(lia))) as L. change (976<=upn n) in L.
 pose proof (lin3ya4_miss1.paid_near 1 9 (upn n) v _ f (le_n 1) (proj1 lin3xv7_root.rok_nine) (proj2 lin3xv7_root.rok_nine) ltac:(lia) Sl Fr (extra_end n C K E Big)) as Rd.
 destruct (mark_half n C K E) as (J & Cc & Hs).
 refine (@lin3yc1_form.form_from true 1 9 n m t C _ _ _ _ _ _ Er _ Rd _ _).
 - intros So R. destruct (marks_ok n C K E) as (New & Steps).
   pose proof (proj1 (proj1 (lin3h70_root.bottom_readyL true (level n) ltac:(lia)))) as Deck.
   pose proof (lin3x08_tick.goes_walk _ _ _ _ (slotRuns (upn n) v R)
     (lin3e669_place.install_any (d0 n) (r0 n) C (markerAt 2 C) Deck So ltac:(lia) Steps (proj2 (proj2 (proj2 E))))) as Act.
   rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
   do 4 eexists. split;[|split;[exact Act|]].
   + unfold v. rewrite Er,lin3e323_base.split_trail. reflexivity.
   + rewrite Hs. exact (lin3e716_rear.keep_paid _ _ _ _ _ New).
 - pose proof (lin3ya4_miss1.slotG_le 1 (upn n) v). lia.
 - rewrite Hs. exact (low_all n C K E).
Qed.
End lin3xx9_root.

Module lin3yb1_root.
(* The root starts at C if it pays then, and at C+1 otherwise. *)
Import Individual62 lin3e41_tow.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
Definition rootX (k:nat) : Z := lin3e573_order.valueAt (d0 k) (r0 k) (rootC k) (markerAt 2 (rootC k)).
Definition rootPays (k:nat) : Prop := lin3h68_root.rootFirstL true k (rootC k).
Definition pays_dec k : {rootPays k}+{~rootPays k}.
Proof.
 unfold rootPays,lin3h68_root.rootFirstL. cbv zeta. destruct (Z_le_dec (tollL (dP (d0 k))) (lin3e570_row.rowPrice (d0 k) (r0 k) (rootC k))) as [A|A];[left;left;exact A|].
 destruct (Nat.eq_dec (rootC k mod 2) 1) as [B|B];[|right;tauto]. destruct (Z_lt_dec (AP (dP (d0 k))) (lin3e570_row.rowPrice (d0 k) (r0 k) (rootC k))) as [D|D];[left;right;exact (conj B D)|right;tauto].
Defined.
Definition rootS (k:nat) : nat := if pays_dec k then rootC k else S (rootC k).
Lemma start_range k : rootC k<=rootS k<=S (rootC k).
Proof. unfold rootS. destruct (pays_dec k);lia. Qed.
End lin3yb1_root.

Module lin3xy3_ladder.
(* The ladder at the root date C odd, price x at most AP with 352 X < 15 A, for either start mass.
   visit_low : the contact visit on rung j leaves cascadeBack P j;   rung_of : x is on rung 0 or 1;
   read_rung : at C = 1 mod 4 (full fee, no older word) the next pass reads it, front F1, growth 2P+6+h (lin3xx7_read.read_slot). *)
Import Znumtheory Zpow_facts lin3r_rules lin3e9_unit lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick
 lin3h15_base lin3e35_kap.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation saved := lin3e594_prefix.saved.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Local Notation lx := lin3yb1_mnum.lx.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation backB := lin3yb1_mway.backB.
Local Notation firstOverL := lin3h68_root.firstOverL.
Section Rung.
Variables (n C j:nat).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL LINE_ k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+j<p.
Hypothesis On : lin3xu2_core.onStrip p j x.
Lemma cap_at : lin3xy3_scan.capL LINE_ k C. Proof. exact (conj Odd Cap). Qed.
Lemma ge_one : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Theorem visit_low g b : lin3e776_enough.enoughSlot p g -> lin3yc1_form.visitAt n C (sixGap p) (Some g) b (backB (fun q=>lin3xu2_row.cascadeBack q j) p x (Some g) b).
Proof.
 intros Fee _ R. destruct (lin3xy3_scan.short_scanL LINE_ k C K F cap_at) as (Scan & LP & RL & New).
 pose proof (lin3xu2_inst.cascade_low k 3 _ _ g (runsB p b R) j ltac:(clear - K;lia) J Scan) as W. cbv zeta in W,LP,RL,New. change (dP (low n)) with p in W,LP,RL.
 rewrite LP in W. specialize (W (lin3yb1_mnum.lx_res k C K F ge_one) On Fee). rewrite RL in W.
 rewrite (lin3h70_root.bottom_cashL LINE_ k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & ->). split;[exact New|]. reflexivity.
Qed.
Lemma slot_low : exists e a b,lin3xt9_core.ddSlot p x e a b.
Proof.
 destruct (lin3xy3_scan.short_scanL LINE_ k C K F cap_at) as (Scan & LP & _). cbv zeta in Scan,LP. set (rs:=saved (low n) (seed n) C (markerAt 2 C)) in *. set (a:=lin3e570_row.rowIn (low n) (seed n) C) in *.
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V _].
 pose proof (lin3e669_align.floor_value (low n) (seed n) C 0 V ltac:(clear;lia)) as A0. rewrite (lin3xu3_back.value_zero (low n) (seed n) C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo (low n)) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xd0_row.cross_short (low n) a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP (low n))) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by (clear - A0;lia);clear - A0;lia)) as (Bs & u & b & _ & E0 & CD & _).
 change (lin3e41_tow.dP (low n)) with p in CD,LP. rewrite LP in CD.
 eexists. exists u,b. exact (conj E0 CD).
Qed.
Hypothesis J2 : j<=p/2.
Variables (h : nat) (mg : Z).
Hypothesis H1 : h<=1.
Hypothesis Ok0 : lin3f10_guard.rOK mg.
Hypothesis Ok1 : lin3f10_guard.rOK (mg+1).
Theorem read_rung a : oddSlot p a None -> lin3xv7_root.readP h mg p (backB (fun q=>lin3xu2_row.cascadeBack q j) p x a None) lin3f27_link.F1 (2*p+(6+h)).
Proof.
 intro Sa. destruct (lin3yb1_mnum.lx_nums k C K F ge_one) as (Rg & Ch & M4 & X3 & X0).
 destruct Sa as [(g & -> & _ & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & _ & Eb & _)];[|discriminate Eb].
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) (lin3yb1_mnum.lx_res k C K F ge_one)) as W. change (lin3e38_lvl.PL k 1) with p in W.
 pose proof (lin3xx7_read.room_two p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 W X0 Cap slot_low On g Fl Fu Fr3) as Rm.
 exact (lin3xx7_read.read_slot p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 W X0 Cap slot_low On h mg g None H1 Ok0 Ok1 (conj Fu Rm)).
Qed.
End Rung.
Lemma rung_room k j : 7<=k -> j<=1 -> k+5+j<upperP k /\ j<=upperP k/2.
Proof.
 intros K J. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with (upperP k) in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with (upperP k) in S0. split;[lia|]. apply Nat.div_le_lower_bound;lia.
Qed.
Lemma rung_of k C : 7<=k -> firstOverL LINE_ k C -> 1<=C -> (lx k C<=AP (upperP k))%Z -> (352*4^Z.of_nat (upperP k)<15*lin3e772_index.chargeAt (upperP k) (lx k C))%Z ->
 exists j,j<=1 /\ lin3xu2_core.onStrip (upperP k) j (lx k C).
Proof.
 intros K F C1 Cap Lo. destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). set (q:=upperP k) in *. pose proof (lin3e38_sz.AP_R q Rg) as AE. pose proof (lin3e38_sz.L_A q Rg) as LA.
 pose proof (lin3e774_residue.scaleS q) as S1. pose proof (proj1 Rg) as B. assert (Sp:lin3e774_residue.scale (S (q-1))=lin3e774_residue.scale q) by (f_equal;lia).
 destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt q (lx k C)) (472*4^Z.of_nat q)) as [H|H];[exists 0|exists 1];(split;[(clear;lia)|]);
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt in *;cbn [lin3xu2_seed.raise];
 change (4^Z.of_nat q)%Z with (lin3e774_residue.scale q) in *;rewrite ?Sp,?S1;split;(clear - AE Cap H LA Lo Sp q;lia).
Qed.
End Mass.
End lin3xy3_ladder.

Module lin3xy3_slot.
(* The slot after the line's root at C = 1 mod 4 for a price up to 6 X, with the steps of lin3xv5_poly. *)
Import Znumtheory Zpow_facts lin3e38_fin lin3e35_kap lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3h15_e505_step
 lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+13).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<C -> RLt ka Q.
Hypothesis Low : (x0<=6*4^Z.of_nat P0)%Z.
Lemma k7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma low_four : (x0<=6*4^Z.of_nat P0)%Z. Proof. exact Low. Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma early_at (v j:nat) : 2<=v -> v<C -> j=markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true ka v) j).
Proof. intros L U ->. exact (@lin3h99_price.early_gen true ka v (PeanoNat.Nat.le_trans 5 7 _ ltac:(lia) k7) L (Lim v U)). Qed.
Lemma wide_contact : lin3xv5_poly.widePriceV P0 (lin3e257_gate.outR d0 (@due true ka C) (2*m+7)).
Proof.
 assert (E:lin3e257_gate.outR d0 (@due true ka C) (2*m+7)=x0).
 { rewrite mark_c,(lin3h70_root.bottom_priceL true ka C (2*m+7) ltac:(clear - K;lia)). symmetry. exact (@lin3h15_e505_pay.mark_out true ka C (2*m+7) ltac:(clear - K;lia)). }
 rewrite E. destruct (lin3h70_root.bottom_readyL true ka ((PeanoNat.Nat.le_trans 5 7 _ ltac:(lia) k7))) as (Vi & _).
 split;[|split;[exact low_four|]].
 - rewrite mark_c. pose proof (lin3e669_align.floor_value _ _ C (2*m+7) Vi ltac:(clear;lia)) as H.
   change (lin3e38_fin.lo2K ka<=valueAt d0 r0 C (2*m+7))%Z in H. unfold lin3e38_fin.lo2K in H. revert H. generalize (valueAt d0 r0 C (2*m+7)). clear. intros. lia.
 - apply lin3e725_tag.plain_digit;[exact (lin3xf3_guard.pl0 n K)|rewrite mark_c;clear;lia].
Qed.
Lemma root_form : lin3x03_mid.cutRow n m 2=@advance true ka C (@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))).
Proof. replace C with (S (2*((2*m+4)+2))) by (clear;lia). reflexivity. Qed.
Theorem line_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 2) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3).
Proof.
 rewrite root_form,(@lin3h99_nine.two_adv true ka (2*((2*m+4)+2)) C ((2*m+4)+2)). replace (S (2*m+4+2)) with (2*m+7) by (clear;lia).
 split;[|reflexivity].
 pose proof (lin3i43_rslot.reg_rootG ka (PeanoNat.Nat.le_trans 5 7 _ ltac:(lia) k7)) as Rg. pose proof (lin3i43_rslot.four_rootG ka) as F4.
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & _).
 pose proof (@lin3h99_price.refund_gen true ka (2*m+4) Rg F4
   (early_at (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (early_at (2*(2*m+4+2)) (2*m+4+2) ltac:(clear;lia) ltac:(clear;lia) T4) as A0.
 pose proof (lin3xv5_poly.wide_savedV P0 _ _ _ Rg F4 A0 wide_contact (lin3x93_wide.rich_richW _ _ Zr)) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact F4|]. split;[exact (lin3xv5_poly.wide_middleV P0 _ Rg F4 wide_contact)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 Rg))|exact (proj2 S0)].
Qed.
End Line.
End lin3xy3_slot.

Module lin3yb1_ladder3.
(* The ladder at the root date C odd, price x at most AP with 352 X < 15 A, for either start mass and head digit.  X = 4^P, A = 12P+16+4x.
   slot_exact : the slot at C = 4m+15 is (Some (train_cost P b c), Some gf), b = lx k (4m+13), c = lx k (4m+14);
   read_word  : the pass reads cascadeBack P j over it when the fee's rest holds the word of size 2P+2;
   fee_clear : at rung zero the rest is outside the thin set, so lin3xy4_cell.read_pair applies;
   high_form  : the root has the form lin3yc1_form.rootForm (C = 1 mod 4 by lin3xy3_ladder.read_rung). *)
Import Znumtheory Zpow_facts lin3r_rules lin3e9_unit lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3e35_kap.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Local Notation lx := lin3yb1_mnum.lx.
Local Notation backB := lin3yb1_mway.backB.
Local Notation P n := (upperP (level n)).
Local Notation X n := (4^Z.of_nat (upperP (level n)))%Z.
Import lin3xu2_core lin3xu2_row.
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation train := lin3e271_full.train_cost.
Local Notation early := lin3e722_price.earlyPrice.
Local Notation FV := lin3f27_link.FV.
Lemma outR_lx ka v j : 7<=ka -> j=markerAt 2 v -> lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due LINE_ ka v) j=lx ka v.
Proof. intros K ->. unfold lin3yb1_mnum.lx. rewrite (lin3h70_root.bottom_priceL LINE_ ka v _ ltac:(lia)). symmetry. exact (@lin3h15_e505_pay.mark_out LINE_ ka v _ ltac:(lia)). Qed.
Theorem slot_exact n m : 7<=level n -> (forall Q,Q<=4*m+14 -> @rootLimit LINE_ (level n) Q) -> exists gf,
 lin3x03_quiet.cutRow n m 3=(markerAt 2 (4*m+15),sixGap (P n),Some (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14))),Some gf) /\
 early (P n) (lx (level n) (4*m+13)) /\ early (P n) (lx (level n) (4*m+14)) /\ lin3h97_link.pairOK (P n) (train (P n) (lx (level n) (4*m+13)) (lx (level n) (4*m+14))) gf.
Proof.
 intros K H.
 assert (E:lin3x03_quiet.cutRow n m 3=@advance LINE_ (level n) (S (S (2*((2*m+4)+2)))) (@advance LINE_ (level n) (S (2*((2*m+4)+2))) (@advance LINE_ (level n) (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ (level n) (2*m+4)))))) by reflexivity.
 rewrite lin3x17_rootq.three_adv in E.
 pose proof (proj1 (lin3x17_rootq.root_slot n m ltac:(clear - K;lia) H)) as Sl. rewrite E in Sl|-*. clear E. change (dP (low n)) with (P n) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & Pr).
 destruct (lin3h99_price.tops (2*m+4)) as (_ & _ & _ & _ & T5). destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (lin3yb1_mslot.early n K (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T5;f_equal;lia)) as Pb.
 pose proof (lin3yb1_mslot.early n K (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T6;f_equal;lia)) as Pc.
 assert (V1:lin3e257_gate.outR (low n) (@due LINE_ (level n) (S (2*((2*m+4)+2)))) (S ((2*m+4)+2))=lx (level n) (4*m+13)).
 { replace (S (2*((2*m+4)+2))) with (4*m+13) by lia. apply outR_lx;[exact K|]. unfold lin3e259_index.markerAt. apply (Nat.div_unique _ 2 _ 0);lia. }
 assert (V2:lin3e257_gate.outR (low n) (@due LINE_ (level n) (S (S (2*((2*m+4)+2))))) (S ((2*m+4)+2))=lx (level n) (4*m+14)).
 { replace (S (S (2*((2*m+4)+2)))) with (4*m+14) by lia. apply outR_lx;[exact K|]. unfold lin3e259_index.markerAt. apply (Nat.div_unique _ 2 _ 1);(clear;lia). }
 eexists. split;[|split;[rewrite <-V1;exact Pb|split;[rewrite <-V2;exact Pc|rewrite <-V1,<-V2;exact Pr]]].
 rewrite <-V1,<-V2. f_equal. f_equal. f_equal. unfold lin3e259_index.markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply (Nat.div_unique _ 2 _ 0);lia.
Qed.
Section Rung.
Variables (n C j:nat) (b c:Z) (gf:N).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Local Notation g := (train (upperP (level n)) b c).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL LINE_ k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+j<p.
Hypothesis J2 : j<=p/2.
Hypothesis On : onStrip p j x.
Hypothesis Eb : early p b.
Hypothesis Ec : early p c.
Hypothesis Pok : lin3h97_link.pairOK p g gf.
Local Notation Br := (backB (fun q=>cascadeBack q j) p x (Some g) (Some gf)).
Lemma c_one : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Lemma reg_a : lin3e42_fast.RegA p. Proof. exact (lin3e42_fast.regA_PL k 1 ltac:(lia)). Qed.
Lemma fee_top : (Z.of_N g<=64*lin3e93_sweep.p4 (Pnx p))%Z.
Proof.
 destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & _).
 pose proof (lin3e722_place.good_fee p b c reg_a M4 Eb Ec) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx p)). lia.
Qed.
Lemma windowed_x : lin3xu2_seed.windowed p (k+5) x.
Proof. exact (lin3xu2_enter.windowed_root k x ltac:(clear - K;lia) (lin3yb1_mnum.lx_res k C K F c_one)). Qed.
Variables (h : nat) (mg : Z).
Hypothesis H1 : h<=1.
Hypothesis Ok0 : lin3f10_guard.rOK mg.
Hypothesis Ok1 : lin3f10_guard.rOK (mg+1).
Local Notation readAt := (lin3xv7_root.readP h mg).
Theorem read_word : (150*charge p (lowered p j x)<=3999*scale p)%Z -> readAt p Br FV (4*p+13).
Proof.
 intro W. destruct (lin3yb1_mnum.lx_nums k C K F c_one) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3xy3_ladder.slot_low n C K F Odd Cap) as Sl.
 pose proof (lin3xx7_read.room_zero p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 windowed_x X0 Cap Sl On b c reg_a Eb Ec W) as Rm.
 destruct Pok as (_ & Pb & _ & Rb).
 exact (lin3xx7_read.read_slot p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 windowed_x X0 Cap Sl On h mg g (Some gf) H1 Ok0 Ok1 (conj fee_top (conj Rm (conj Pb Rb)))).
Qed.
End Rung.
(* The ordinary bound for the fee applies at index zero. For
   C = 4m+15, its prices at C-2 and C-1 already have the common residue. *)
Lemma fee_clear k m x : 7<=k -> 2*(8*k+64)<=4*m+15 ->
 let p:=upperP k in let b:=lx k (4*m+13) in let c:=lx k (4*m+14) in
 lin3e42_fast.RegA p -> (0<lin3xy4_rest.restForm p x b c)%Z ->
 ~lin3xw8b_num.thin7 p (Z.to_N (lin3xy4_rest.restForm p x b c)).
Proof.
 intros K Big p b c RA Pos.
 refine (lin3xy4_cell.thin_none k 0 0 p x b c ltac:(lia) ltac:(lia) ltac:(lia) eq_refl _ RA Pos).
 assert (Both:forall u,4*m+13<=u ->
   (2^(16*(Z.of_nat k+Z.of_nat 0+11)) | lx k u-lin3e39_inst.cT k 0)%Z).
 { intros u U. refine (lin3xz3_adic.marked k 0 0 ltac:(lia) ltac:(lia) _ _ u (markerAt 2 u)
     (lin3xx0_contact.t1 k ltac:(lia)) eq_refl eq_refl (lin3yb1_mnum.mark_le u ltac:(lia)) _).
   rewrite lin3yb1_mnum.mark_gap by lia. change (2^Z.of_nat 0)%Z with 1%Z.
   pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia. }
 split;apply Both;lia.
Qed.
Lemma prices_low n C : 7<=level n -> firstOverL LINE_ (level n) C -> C mod 2=1 -> (lx (level n) C<=AP (P n))%Z -> forall i,i<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C i<=AP (P n))%Z.
Proof.
 intros K F Odd Cap i I. assert (C1:1<=C) by (pose proof (Nat.div_mod_eq C 2);lia). destruct (lin3h70_root.bottom_readyL LINE_ (level n) (ltac:(clear - K;lia))) as [V _]. pose proof V as (D & _ & Cp & _).
 pose proof (lin3yb1_mnum.mark_le C C1) as ML. destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & Hm).
 exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (low n) (seed n) C i C (markerAt 2 C) D Cp ltac:(clear - Hm I ML;lia) ltac:(clear - ML;lia) (le_n _) ltac:(clear - Hm I;lia)) Cap).
Qed.
Theorem high_form h mg n m t C : h<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3yc1_form.rootDay n m t C -> C mod 2=1 ->
 (lx (level n) C<=AP (P n))%Z -> (352*X n<15*charge (P n) (lx (level n) C))%Z -> lin3yc1_form.rootForm h mg n m t C.
Proof.
 intros H1 Ok0 Ok1 (K & F & K41 & Ec & T3) Odd Cap Lo. pose proof (Nat.div_mod_eq C 2) as D2. assert (C1:1<=C) by lia. assert (T13:t=1 \/ t=3) by lia. destruct T13 as [->| ->].
 { destruct (lin3xy3_ladder.rung_of (level n) C K F C1 Cap Lo) as (j & J1 & On). destruct (lin3xy3_ladder.rung_room (level n) j K J1) as (J & J2).
   destruct (lin3yb1_mslot.slot_one n m K (fun q H=>proj1 F q ltac:(lia))) as (a & b & Er & Sa & ->). replace (4*m+13) with C in Er by lia.
   pose proof Sa as [(g & -> & _ & _ & En)|(v1 & v2 & gf & _ & Eb & _)];[|discriminate Eb].
   exact (lin3yc1_form.form_from h mg n m 1 C _ _ _ _ lin3f27_link.F1 _ Er (lin3xy3_ladder.visit_low n C j K F Odd Cap J On g None En) (lin3xy3_ladder.read_rung n C j K F Odd Cap J On J2 h mg H1 Ok0 Ok1 (Some g) Sa) ltac:(lia) (prices_low n C K F Odd Cap)). }
 assert (EC:C=4*m+15) by lia.
 pose proof (lin3e42_fast.regA_PL (level n) 1 ltac:(lia)) as Ra0. change (lin3e38_lvl.PL (level n) 1) with (P n) in Ra0.
 destruct (slot_exact n m K (fun Q H=>proj1 F Q ltac:(lia))) as (gf & Er & Eb & Eg & Pok). rewrite <-EC in Er.
 destruct (lin3xy3_ladder.rung_of (level n) C K F C1 Cap Lo) as (j & J1 & On). destruct (lin3xy3_ladder.rung_room (level n) j K J1) as (J & J2).
 destruct (lin3yb1_mnum.lx_nums (level n) C K F C1) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 refine (lin3yc1_form.form_from h mg n m 3 C _ _ _ _ FV (4*P n+13) Er (lin3xy3_ladder.visit_low n C j K F Odd Cap J On _ (Some gf) (lin3e776_enough.fee_enough (P n) _ _ (proj1 Ra0) (proj1 Eb) (proj1 Eg))) _ ltac:(lia) (prices_low n C K F Odd Cap)).
 destruct (Z_le_gt_dec (150*charge (P n) (lowered (P n) j (lx (level n) C))) (3999*scale (P n))) as [W|W].
 - exact (read_word n C j _ _ gf K F Odd Cap J J2 On Eb Eg Pok h mg H1 Ok0 Ok1 W).
 - assert (J0:j=0). { destruct j as [|j];[reflexivity|exfalso]. pose proof (lin3xv7_three.rung_low (P n) (S j) _ Rg ltac:(clear - Big J1;lia) X3 Cap On ltac:(clear;lia)). lia. }
   subst j. replace (lowered (P n) 0 (lx (level n) C)) with (lx (level n) C) in W by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];symmetry;apply Z.sub_0_r).
   assert (Hi:(15*charge (P n) (lx (level n) C)<=472*X n)%Z).
   { pose proof (lin3e774_residue.scaleS (P n)) as S1. assert (Sp:scale (S (P n-1))=scale (P n)) by (f_equal;lia). clear - On S1 Sp Big. unfold lin3xu2_core.onStrip in On. cbn [lin3xu2_seed.raise] in On.
     unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt in *. change (4^Z.of_nat (P n))%Z with (scale (P n)). rewrite ?Sp,?S1 in On. lia. }
   unfold lin3e772_index.chargeAt in W,Hi,Lo. change (scale (P n)) with (X n) in W.
   pose proof (lin3xu2_enter.windowed_root (level n) _ ltac:(lia) (lin3yb1_mnum.lx_res (level n) C K F C1)) as Win.
   destruct Pok as (_ & Pb & _ & Rb).
   exact (lin3xy4_cell.read_pair (P n) (level n+5) (lx (level n) C) _ _ Ra0 M4 X3 ltac:(lia) J Win X0 Cap
     (lin3xy3_ladder.slot_low n C K F Odd Cap) On Eb Eg (Z.gt_lt _ _ W) Hi (fee_clear (level n) m _ K ltac:(lia) Ra0)
     gf h mg H1 Ok0 Ok1 Pb Rb).
Qed.
End Mass.
End lin3yb1_ladder3.

Module lin3xy3_mid.
(* The occupied root at C = 4m+13 with 15 A <= 352 X. The visit changes slot one into slot two.
   one_form uses mid_walk for this change and slot_near to read the result. *)
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e288_reserve
 lin3e525_tick lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Section Occ.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+1).
Local Notation row t := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Lemma band_slot : exists a:Z,(0<=a)%Z /\ lin3e288_reserve.rich up (rfd DL) /\
 row 1=(markerAt 2 CR,lin3e525_tick.sixGap up,Some (lin3e288_reserve.hold up (rfd DL) a),@None N).
Proof.
 exists (lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)).
 assert (K7:7<=ka) by (clear - K;lia).
 split;[|split].
 - destruct (lin3h70_root.bottom_readyL true ka (ltac:(clear - K7;lia))) as [V _].
   assert (E:lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)=lin3e573_order.valueAt d0 r0 (2*(DL+2)) (DL+2)).
   { rewrite <-(lin3h70_root.bottom_cashL true ka (2*(DL+2))) by (clear - K;lia). reflexivity. }
   rewrite E. pose proof (lin3e669_align.floor_value d0 r0 (2*(DL+2)) (DL+2) V ltac:(clear;lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). exact (Z.le_trans _ _ _ LO X).
 - apply (@lin3h18_call.refund_rich true ka DL ltac:(clear - K7;lia)).
   apply Lim. clear. lia.
 - assert (E:markerAt 2 CR=S (DL+2)).
   { unfold lin3e259_index.markerAt. replace (CR+1) with (S (DL+2)*2) by (clear;lia). apply Nat.div_mul. discriminate. }
   rewrite E. clear. cbn [lin3x03_quiet.quietRow]. unfold advance,startRow. cbn [lin3e257_budget.localNext].
   change (dP d0) with up. unfold lin3e288_reserve.hold. reflexivity.
Qed.
Lemma band_row : @advance true ka CR (row 1)=row 2.
Proof. rewrite (lin3x03_quiet.quiet_last ka 1). reflexivity. Qed.
End Occ.
Local Notation lx := (@lin3yb1_mnum.lx true).
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation charge k x := (lin3e772_index.chargeAt (upperP k) x).
Section One.
Variables (n m:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Local Notation C := (2*(2*m+4+2)+1).
Local Notation row t := (lin3x03_mid.cutRow n m t).
Local Notation F1 := lin3f27_link.F1.
Local Notation G := (@lin3h17_e512_turn.refund true (level n) (2*m+4)).
Local Notation fee a := (lin3e288_reserve.hold P G a).
Theorem one_form : @lin3yc1_form.rootDay true n m 1 C -> (lx k C<=lin3e9_unit.AP P)%Z ->
 (15*charge k (lx k C)<=352*X k)%Z -> @lin3yc1_form.rootForm true 1 9 n m 1 C.
Proof.
 intros Day Cap Hi. pose proof Day as (K & F & Big & _).
 assert (O:C mod 2=1) by (rewrite lin3x08_plug.date_one;apply lin3x08_plug.odd_one).
 destruct (band_slot n m K (proj1 F)) as (a & Pos & Rich & Er).
 destruct (lin3yc1_miss.odd_row 1 (le_n 1) n m 1 C Day O) as (g & b & E & _ & En).
 fold (row 1) in Er. rewrite Er in E. injection E as Eq _. subst g.
 assert (Hg:(4100<=fee a)%N).
 { change (lin3e776_enough.enoughSlot P (fee a)) in En. unfold lin3e776_enough.enoughSlot in En. pose proof (lin3e774_residue.scale_pos P). nia. }
 pose proof (lin3xy3_scan.edge_band k C K F O Hi) as Pr.
 assert (Low:(lx k C<=6*X k)%Z) by (unfold lin3e772_index.chargeAt in Hi;lia).
 pose proof (proj1 F) as Lim. rewrite lin3x08_plug.date_one in Lim,Low.
 destruct (lin3xy3_slot.line_slot n m K Lim Low) as (Sl & Fr).
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as L. change (976<=P) in L.
 pose proof (lin3ya4_miss1.slot_near 1 9 P (row 2) F1 (le_n 1) (proj1 lin3xv7_root.rok_nine) (proj2 lin3xv7_root.rok_nine) ltac:(lia) Sl Fr) as Rd.
 refine (@lin3yc1_form.form_from true 1 9 n m 1 C _ _ _ (lin3e729_slots.slotRuns P (row 2)) F1 (lin3ya4_miss1.slotG 1 P (row 2)) Er _ _ _ (lin3yb1_ladder3.prices_low n C K F O Cap)).
 - intros _ R. destruct (lin3xy3_scan.mid_walk true k C G a [] R K F Pr Rich Pos Hg) as (Act & So).
   rewrite <-Er in Act. unfold lin3x03_quiet.cutRow in Act,Er. rewrite band_row in Act.
   do 4 eexists. split;[|split;[exact Act|]].
   + rewrite Er. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ].
     unfold lin3e594_prefix.passGaps. rewrite lin3h90_root.bottom_writesL by lia. reflexivity.
   + rewrite (lin3x10_mergeroot.half_odd C O).
     assert (M:markerAt 2 C=S (2*m+4+2)) by (unfold lin3e259_index.markerAt;replace (C+1) with (S (2*m+4+2)*2) by lia;rewrite Nat.div_mul by lia;reflexivity).
     rewrite M in So |- *. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
     cbn [lin3x03_quiet.cutRow lin3x03_quiet.quietRow lin3h15_e505_step.advance lin3e257_budget.localNext lin3h16_e512_turn.startRow lin3e729_slots.slotRuns].
     rewrite <-lin3h90_root.bottom_writesL by lia. apply lin3e716_fields.root_kept. exact So.
 - intros y s Y U. exact (Rd y s Y ltac:(lia)).
 - pose proof (lin3ya4_miss1.slotG_le 1 P (row 2)).
   pose proof (lin3ya4_miss1.slotG_ge 1 P (row 2) F1 Fr ltac:(discriminate)). lia.
Qed.
End One.
End lin3xy3_mid.

Module lin3yc1_child.
(* The root of a child, pinch or fold level from the common form lin3yc1_form.rootForm, at the root date C = rootDate k, k = level (S n0).
   slots_child : the slot cutRow is the child's slot lin3e720_land.slots k C (the refund of the last call is the normal gap);
   form_child  : the form gives lin3xt2_prod.RootLawB and the reading, from any bottom;
   day         : the premises rootDay, k >= 7;
   miss_child, high_child : the two classes, the missing root and the ladder above 352 X. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e227_upper lin3e668_law lin3e671_law lin3e259_index
 lin3e257_measured lin3e669_origin lin3e669_entry lin3e673_free lin3e720_land lin3e786_fields lin3v09_root.
Local Notation due := lin3e504_hist.due.
Lemma pay_at k Q j : 4<=k -> @lin3h15_e505_pay.exitPay false k Q j=lin3e530_ledger.passAt lin3e27_geo.lam2 (lin3e38_k2.kap2K k) (due k 0) Q j.
Proof. intro K. rewrite <-(@lin3h15_e505_pay.mark_out false k Q j K). symmetry. exact (lin3e669_origin.bottom_price k Q j K). Qed.
Lemma gap_refund k m : 4<=k -> Z.to_N (lin3e549_second.normalGap k (S m))=@lin3h17_e512_turn.refund false k (2*m+4).
Proof.
 intro K. set (u:=S m). destruct (lin3e549_four.cycle_payments lin3e27_geo.lam2 (lin3e38_k2.kap2K k) (due k 0) ltac:(unfold lin3e27_geo.lam2;lia) (4*u+3) (2*u+1) ltac:(lia)) as (_ & B & C & D & _).
 unfold lin3h17_e512_turn.refund,lin3h16_e512_range.payout,lin3h16_e507_seq.fee. cbv zeta. rewrite !pay_at by exact K.
 replace (2*(2*m+4)+3) with (S (S (S (S (4*u+3))))) by (unfold u;lia). replace (2*(2*m+4)+2) with (S (S (S (4*u+3)))) by (unfold u;lia). replace (2*(2*m+4)+1) with (S (S (4*u+3))) by (unfold u;lia).
 replace (S (S (2*m+4))) with (S (S (S (2*u+1)))) by (unfold u;lia). replace (S (2*m+4)) with (S (S (2*u+1))) by (unfold u;lia).
 rewrite B,C,D. unfold lin3e549_second.normalGap. rewrite (Z2N.inj_sub _ 2) by lia. reflexivity.
Qed.
Theorem slots_child n m t C : 4<=level n -> t<=3 -> C=4*m+12+t -> @lin3x03_quiet.cutRow false n m t=slots (level n) C.
Proof.
 intros K T E. set (k:=level n) in *. assert (Fc:finalCall C=m) by (unfold finalCall;symmetry;apply (Nat.div_unique _ 4 _ t);lia).
 assert (Tp:tailPhase C=t) by (unfold tailPhase;rewrite Fc;unfold lin3e549_bounds.callDate;lia).
 unfold slots. rewrite Fc,Tp. cbv zeta. unfold lin3x03_quiet.cutRow. fold k.
 assert (L:lin3e551_gap.launch (S m)=2*((2*m+4)+2)) by (unfold lin3e551_gap.launch;lia). rewrite L.
 assert (Mk:markerAt 2 (2*((2*m+4)+2))=2*m+4+2) by (unfold markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);lia). rewrite Mk.
 rewrite (gap_refund k m K). unfold lin3h16_e512_turn.startRow.
 assert (St:forall Q v,lin3e257_forget.moveR (lowD k 3) (due k Q,v)=(due k (S Q),@lin3h15_e505_step.advance false k Q v)).
 { intros Q v. unfold lin3e257_forget.moveR,lin3h15_e505_step.advance. cbn [fst snd]. f_equal. symmetry. exact (@lin3h15_e504_hist.due_step false k Q K). }
 destruct t as [|[|[|[|t]]]];[| | | |exfalso;lia];unfold lin3e257_forget.atR;cbn [Nat.iter nat_rect lin3x03_quiet.quietRow];rewrite ?St;cbn [snd];reflexivity.
Qed.
Theorem visit_child n0 G a b B f : let k:=level (S n0) in let C:=rootDate k in 6<=k -> slots k C=(markerAt 2 C,G,a,b) -> @lin3yc1_form.visitAt false (S n0) C G a b B ->
 lin3xt2_prod.RootLawB n0 (lin3xt2_prod.mkG (S C) (markerAt 2 C) B f).
Proof.
 intros k C K Sl Vi U c (Arr & Rear & _). pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. fold k C in F,Arr,Rear.
 destruct (landed_fields (S n0) C c U (lin3r_rules.le_4_6 _ K) F Arr) as (G' & a' & b' & Vis & _ & _ & I & At).
 fold k in Vis,I,At. rewrite Sl in Vis. injection Vis as EG Ea Eb. subst G' a' b'. destruct (Vi I U) as (T0 & z0 & w & Y & E0 & Act & Kp).
 assert (At2:onRoot (S n0) T0 C z0 c).
 { unfold onRoot,lin3h05_origin.freeAt,lin3h05_origin.freeAtO,lin3e20_zone.denZ in *. cbv zeta in *. change (@lin3h15_e504_hist.due false (level (S n0)) 0) with (due k 0) in E0. fold k in E0|-*. rewrite E0. exact At. }
 assert (Ed:@lin3h15_e504_hist.due false (level (S n0)) C=lin3e540_touch.atDate k C).
 { rewrite <-(lin3h70_root.bottom_cashL false (level (S n0)) C) by (fold k;lia). exact (root_cash k C (lin3r_rules.le_4_6 _ K)). }
 rewrite Ed in Act. destruct (free_walk (S n0) (lin3e91_chain.Fb1R (S (S n0))) T0 C z0 c Y w (root_room' (S n0) C K F) At2 Act) as (mid & R1 & End).
 assert (Mk:S C/2=markerAt 2 C) by (unfold markerAt;rewrite Nat.add_1_r;reflexivity). rewrite Mk in Kp.
 destruct (lin3xt2_site.left_site (S n0) (B U) mid K (ex_intro _ Y (ex_intro _ w (conj End Kp)))) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
Definition missing k : Prop := (AP (upperP k)<lin3x05_guard.contact k<tollL (upperP k))%Z.
Section Child.
Variable n0 : nat.
Local Notation k := (level (S n0)).
Local Notation C := (rootDate (level (S n0))).
Hypothesis K : 7<=k.
Variables (h : nat) (mg : Z).
Hypothesis H1 : h<=1.
Hypothesis R0 : lin3f10_guard.rOK mg.
Hypothesis R1 : lin3f10_guard.rOK (mg+1).
Definition childLaw : Prop := exists B f gr,
 lin3xt2_prod.RootLawB n0 (lin3xt2_prod.mkG (S C) (markerAt 2 C) B f) /\ upperP k+3<=gr<=4*upperP k+13 /\ lin3xv7_root.readX h mg k B f gr /\
 lin3e725_tag.pricesFit (lowD k 3) (due k 0) (S C) (markerAt 2 C).
Local Opaque rootDate.
Lemma day : exists m t,@lin3yc1_form.rootDay false (S n0) m t C.
Proof.
 pose proof (lin3x05_shape.root_big (S n0) (k-7) ltac:(lia)) as Big. exists ((C-12)/4),((C-12) mod 4).
 split;[exact K|]. split;[exact (root_date k ltac:(lia))|]. split;[exact Big|].
 pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem form_child m t : C=4*m+12+t -> t<=3 -> @lin3yc1_form.rootForm false h mg (S n0) m t C -> childLaw.
Proof.
 intros E T (G & a & b & Br & f & gr & Ct & Vi & Rd & Gr & Pr). exists Br,f,gr. split.
 2: { split;[exact Gr|]. split;[exact Rd|]. unfold markerAt. rewrite Nat.add_1_r.
      apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k ltac:(lia))| |exact Pr].
      pose proof (Nat.div_mod_eq (S C) 2). lia. }
 apply (visit_child n0 G a b Br f ltac:(lia));[|exact Vi]. rewrite <-Ct. symmetry. exact (slots_child (S n0) m t C ltac:(lia) T E).
Qed.
Theorem miss_child : missing k -> childLaw.
Proof. intro Ms. destruct day as (m & t & D). pose proof D as (_ & _ & _ & E & T). exact (form_child m t E T (@lin3yc1_miss.miss_form false h mg H1 R0 R1 (S n0) m t C D Ms)). Qed.
Theorem high_child : C mod 2=1 -> (lin3x05_guard.contact k<=AP (upperP k))%Z -> (352*4^Z.of_nat (upperP k)<15*lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k))%Z -> childLaw.
Proof.
 intros Odd Cap Lo. destruct day as (m & t & D). pose proof D as (_ & _ & _ & E & T). apply (form_child m t E T).
 exact (@lin3yb1_ladder3.high_form false h mg (S n0) m t C H1 R0 R1 D Odd Cap Lo).
Qed.
End Child.
End lin3yc1_child.

Module lin3ya6_miss9.
(* Separate the odd dates below the threshold from the roots with a common open reading. *)
Import Individual62 lin3e221_loop lin3e223_place lin3e671_law lin3e227_upper.
Local Notation contact := lin3x05_guard.contact.
Local Notation rOK := lin3f10_guard.rOK.
Section Miss.
Variable n0:nat.
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation AP := lin3e9_unit.AP.
Local Notation test := (15*(12*Z.of_nat P+16+4*contact k))%Z.
Local Notation threshold := (352*4^Z.of_nat P)%Z.
Local Opaque lin3e227_upper.tollL rootDate upperP lin3e9_unit.AP.
Definition openRoot : Prop :=
 lin3yc1_child.missing k \/ (C mod 2=1 /\ (contact k<=AP P)%Z /\ (threshold<test)%Z).

Theorem root_split :
 lin3e695_law.rootFirst k C \/
 (~lin3e695_law.rootFirst k C /\ lin3e696_last.rootFull k C) \/
 lin3e670_initial.rootEmpty k C \/ openRoot \/
 (C mod 2=1 /\ (contact k<=AP P)%Z /\ (test<=threshold)%Z).
Proof.
 destruct (lin3xv2_cover.first_dec k C) as [F|NF];[left;exact F|right].
 destruct (Z_le_gt_dec (tollL P) (contact k)) as [T|T].
 { left. split;[exact NF|]. unfold lin3e696_last.rootFull. cbv zeta.
   rewrite lin3i08_join.root_scale. exact T. }
 right. destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA].
 2:{ right. left. left. exact (conj (Z.gt_lt _ _ XA) (Z.gt_lt _ _ T)). }
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|N2];[left;exact (conj Ev XA)|right].
 assert (O:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (Z_le_gt_dec test threshold) as [H|H].
 - right. exact (conj O (conj XA H)).
 - left. right. exact (conj O (conj XA (Z.gt_lt _ _ H))).
Qed.

Theorem open_anyB x mg : 7<=k -> x<=1 -> rOK mg -> rOK (mg+1) -> openRoot ->
 lin3yc1_child.childLaw n0 x mg.
Proof.
 intros K X01 R0 R1 Op. destruct Op as [Ms|(O & Cap & Lo)].
 - exact (lin3yc1_child.miss_child n0 K x mg X01 R0 R1 Ms).
 - exact (lin3yc1_child.high_child n0 K x mg X01 R0 R1 O Cap Lo).
Qed.
End Miss.
End lin3ya6_miss9.

Module lin3ya6_proot.
(* The root decides whether the first row has an extra visit. Both returns use its exact reading. *)
(* Starting at C+1 saves one pass of width P+3. A direct root
   provides this width itself. A root with a single gap gets the
   missing width from an extra visit to the first row. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e671_law lin3e720_land lin3e729_slots lin3xt2_prod lin3xs4_roots.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation botG := lin3i42_link.botG.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation slotG := lin3ya4_miss1.slotG.
Local Notation readX := lin3xv7_root.readX.
Local Notation ready := lin3v13_root.ready.
Local Opaque rootDate upperP.
Definition reading k x mg (R:rootG) (b:bool) : Prop :=
 let C:=rootDate k in let P:=upperP k in
 gH R<=gU R /\ ready k (gU R) (gH R) /\
 exists lo gr, ((gU R=C /\ lo=0) \/ (gU R=S C /\ lo=P+3)) /\
   (if b then 1 else lo)<=gr<=lo+3*P+10 /\ readX x mg k (gB R) (gF R) gr.

Section Law.
Variable n0:nat.
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation h := (lin3e259_index.markerAt 2 C).
Hypothesis K:6<=k.

Lemma root_big : 2*(8*k+64)<=C.
Proof.
 destruct (Nat.eq_dec k 6) as [E|N].
 - rewrite E,(proj1 lin3zh4_num.root6). lia.
 - exact (lin3x05_shape.root_big n (k-7) ltac:(lia)).
Qed.

Lemma ordinary R b : reading k 1 9 R b -> WalkG n0 R.
Proof.
 destruct R as [u m B f]. intros (H & Ok & lo & gr & U & Gr & Rd).
 refine (walk_seed n0 u m B f gr K root_big _ H Ok Rd).
 cbn [gU] in U. lia.
Qed.

Variables (x:nat) (mg:Z).
Hypotheses (X:x<=1) (R0:rOK mg) (R1:rOK (mg+1)).

Definition rootCases : Prop := exists R b,reading k x mg R b /\
 if b then gF R=FE /\ lin3xu0_state.raisedOK k 0 /\ lin3ya6_parts.RootLawAgain n0 R
 else RootLawB n0 R.

Lemma slot_read v f : botOKG P (FE,3) v -> botG (FE,3) v=(f,3) ->
 readX x mg k (slotRuns P v) f (slotG x P v).
Proof.
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as L. change (976<=P) in L.
 intros Bg Fr y s Y Lim En.
 exact (lin3ya4_miss1.slot_near x mg P v f X R0 R1 ltac:(lia) Bg Fr y s Y ltac:(lia) En).
Qed.

(* At the next date a slot with a word supplies at least P+3 cells. *)
Lemma next_slot m v f : m<=S C -> ready k (S C) m ->
 RootLawB n0 (mkG (S C) m (slotRuns P v) f) ->
 botOKG P (FE,3) v -> botG (FE,3) v=(f,3) -> f<>FE -> rootCases.
Proof.
 intros M Ok Law Bg Fr N. pose proof (lin3ya4_miss1.slotG_ge x P v f Fr N).
 pose proof (lin3ya4_miss1.slotG_le x P v).
 exists (mkG (S C) m (slotRuns P v) f),false. split;[|exact Law].
 split;[exact M|]. split;[exact Ok|]. exists (P+3),(slotG x P v).
 split;[right;split;reflexivity|]. split;[lia|exact (slot_read v f Bg Fr)].
Qed.

Theorem root_cases : rootCases.
Proof.
 pose proof root_big as Big. pose proof (lin3r_rules.le_4_6 _ K) as K4.
 assert (Mh:h<=C) by (unfold lin3e259_index.markerAt;pose proof (Nat.div_mod_eq (C+1) 2);lia).
 pose proof (Nat.le_trans _ _ _ Mh (Nat.le_succ_diag_r _)) as Next.
 (* The empty root also covers the small level k=6. *)
 assert (E0:lin3e670_initial.rootEmpty k C -> rootCases).
 { intro E. destruct (lin3v15_empty.empty_slots k K4 E ltac:(lia)) as (Bg & Fr).
   pose proof (lin3v13_root.seed_ready k (S C) (S h) K
     (or_intror (or_intror (conj E (conj eq_refl eq_refl))))) as Sw.
   destruct Fr as [(_ & Ft)|(_ & Ft)];
     exact (next_slot (S h) _ _ ltac:(lia) Sw (void_law n0 K _ E) Bg Ft ltac:(discriminate)). }
 destruct (Nat.eq_dec k 6) as [E|N].
 { apply E0. rewrite E,(proj1 lin3zh4_num.root6). exact (proj2 lin3zh4_num.root6). }
 set (z:=k-7). assert (Kz:k=z+7) by (unfold z;lia).
 pose proof (root_date k K4) as Date.
 pose proof (lin3v15_root.root_slots_any k C K4 Date ltac:(lia)) as Bg.
 destruct (lin3w18_pinch.root_front k C K4 Date ltac:(lia)) as (f & Fr).
 pose proof (lin3ya4_miss1.slotG_le x P (slots k C)) as G.
 destruct (lin3ya6_miss9.root_split n0) as [F|[(NF & Fu)|[E|[Op|(Od & Cap & H)]]]].
 - exists (firstR n0 f),false. split;[|exact (first_law n0 K f F)].
   split;[exact Mh|]. split;[exact (lin3v13_root.seed_ready k C h K (or_introl (conj F (conj eq_refl eq_refl))))|].
   exists 0,(slotG x P (slots k C)). split;[left;split;reflexivity|].
   split;[lia|exact (slot_read _ f Bg Fr)].
 - exists (extraR n0 f),false. split;[|exact (extra_law n0 K f NF Fu)].
   split;[exact Next|].
   split;[exact (lin3v13_root.seed_ready k (S C) h K
     (or_intror (or_introl (conj NF (conj Fu (conj eq_refl eq_refl))))))|].
   exists (P+3),(P+3+slotG x P (slots k C)). split;[right;split;reflexivity|]. split;[lia|].
   pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as L. change (976<=P) in L.
   exact (lin3ya4_miss1.paid_near x mg P (slots k C) (lin3x47_root.fullPay k) f X R0 R1 ltac:(lia)
     Bg Fr (fun w W=>lin3x47_root.full_ends k w K NF Fu W)).
 - exact (E0 E).
 - destruct (lin3ya6_miss9.open_anyB n0 x mg ltac:(lia) X R0 R1 Op) as (B & f' & gr & L & Gr & Rd & Tg).
   exists (mkG (S C) h B f'),false. split;[|exact L].
   split;[exact Next|].
   split;[exact (lin3v13_root.next_ready k K Tg)|].
   exists (P+3),gr. split;[right;split;reflexivity|]. split;[lia|exact Rd].
 - pose proof (lin3v13_root.next_ready k K
     (lin3x05_guard.odd_tags k K Od (lin3x05_guard.half_early k K Od Cap))) as Ok.
   destruct (lin3xv2_cover.odd_mod4 n0 z Kz Od) as [M|M].
   { destruct (lin3xv5_root.slots_v k K ltac:(lia) M
       ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia)) as (B & T).
     exact (next_slot h _ F1 Next Ok (lin3ya6_parts.one_B n0 K M H) B T ltac:(discriminate)). }
   (* Only the case C = 3 mod 4 below the threshold revisits the first row above the root. *)
   exists (occR n0 FE),true. split.
   2:{ split;[reflexivity|]. split;[exact (lin3ya6_gone.raised_two k K M ltac:(lia) ltac:(lia))|
       exact (lin3ya6_parts.occ_edge_B n0 K M H)]. }
   split;[exact Next|]. split;[exact Ok|].
   exists (P+3),1. split;[right;split;reflexivity|]. split;[lia|].
   destruct (lin3xv7_root.root_nums k K Od) as (Rg & _ & _ & X3 & X0). pose proof (proj1 Rg) as L.
   destruct (lin3xv7_slot.slot_edge k K M X0 X3 H) as (m & G' & Sl & G3 & Gb).
   unfold occR. cbn [gB gF]. rewrite Sl.
   intros y s Y Lim En. exact (lin3xx3_fit.gap_step x mg P G' y s R0 R1 ltac:(lia) G3 Gb Y ltac:(lia) En).
Qed.
End Law.
End lin3ya6_proot.

Module lin3yb1_edge1.
(* The line's root C = 4m+15 goes over in one visit, for every price with 15 A <= 352 X (edge_step). edgeRootAt : this root, in the level's own numbers. *)
Import Znumtheory Zpow_facts lin3e673_free lin3r_rules lin3b2_rle lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3h15_e505_step lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate
 lin3h18_touch.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation walks := lin3e672_lean.walks.
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lowD3 k := (lin3e257_measured.lowD k 3).
Section Third.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+3).
Local Notation row := (@lin3h16_e512_turn.lastRow true ka (DL+2) (rfd DL)).
Local Notation d0 := (lowD3 ka).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation fee := (@lin3h16_e507_seq.fee true ka (DL+2)).
Local Notation word := (@lin3h16_e512_turn.far true ka (DL+2) (rfd DL)).
Local Notation xC := (@lin3h15_e505_pay.exitPay true ka CR (S (S (DL+2)))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis Price : lin3xb1_scan.mergePriceL true ka CR.
Hypothesis Rt : (15*(12*Z.of_nat up+16+4*xC)<=352*4^Z.of_nat up)%Z.
Hypothesis Late : S CR<lastTurnL ka.
Lemma edge_over : firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma edge_call : CR=lin3e549_bounds.callDate (S m) /\ lin3e557_fields.rootAge (S m)=DL+2.
Proof. unfold lin3e549_bounds.callDate,lin3e557_fields.rootAge. clear. lia. Qed.
Lemma edge_route : lin3e582_route.childReady (2*S up+2) (lin3e229_hit.hitValue up xC (Z.of_N fee)).
Proof.
 destruct edge_call as (E1 & E2).
 pose proof (@lin3x93_route.over_edge true ka (S m)) as R. cbv zeta in R. rewrite <-E1,E2 in R.
 exact (R ltac:(lia) edge_over Rt).
Qed.
Lemma edge_sent : lin3h18_touch.callAmount ka (DL+2) (rfd DL)=lin3e525_tick.further up xC fee word.
Proof. reflexivity. Qed.
Theorem edge_step (FbN:N) (T:list run) (post:list lev) (c:Q*tape) (U T1:list run) (w:list lev) :
 freeAtT n FbN T CR (@lin3h15_e505_step.line true ka CR row post) c ->
 @lin3h15_e505_step.fundsAt true ka CR row ->
 runsZ (Pnx up) post T=U ->
 walks (Pnx up) (lin3h18_touch.callAmount ka (DL+2) (rfd DL)) [] U w T1 ->
 exists dst,c -[tm]->+ dst /\ freeAtT n FbN T1 (S CR) (@lin3h15_e505_step.line true ka (S CR) (startRow (S (S (DL+2))) (rfd (DL+2))) w) dst /\
  lin3e664_solid.intact d0 r0 (S CR) (markerAt 2 (S CR)).
Proof.
 intros Far Fu EU Act2. destruct (lin3xf3_root.third_mark m) as (M1 & M2).
 destruct (lin3xb1_scan.mid_scanL true ka CR K edge_over Price) as (Scan & LP & RL & New). cbv zeta in Scan,LP,RL,New.
 rewrite M1 in Scan,LP,RL,New.
 assert (C0:0<CR) by (clear;lia). assert (K6:6<=ka) by (clear - K;lia).
 assert (W1:lin3e594_prefix.saved d0 r0 CR (S (S (DL+2)))=@lin3h15_e504_class.writes true ka CR (S (S (DL+2)))) by (apply lin3h90_root.bottom_writesL;[exact ltac:(clear - K6;lia)|exact C0]).
 assert (W2:lin3e594_prefix.saved d0 r0 (S CR) (S (S (DL+2)))=@lin3h15_e504_class.writes true ka (S CR) (S (S (DL+2)))) by (apply lin3h90_root.bottom_writesL;[exact ltac:(clear - K6;lia)|clear;lia]).
 assert (CX:lin3e570_row.rowIn d0 r0 CR=@lin3h15_e504_hist.due true ka CR) by (apply lin3h70_root.bottom_cashL;exact ltac:(clear - K6;lia)).
 assert (XE:valueAt d0 r0 CR (S (S (DL+2)))=xC) by exact (lin3xf3_root.third_price n m K).
 assert (Sh:row=(S (S (DL+2)),lin3e525_tick.sixGap up,Some fee,Some word)) by exact (lin3h16_e512_turn.last_shape ka (DL+2) (rfd DL)).
 rewrite Sh in Far,Fu.
 pose proof Scan as (_ & _ & _ & _ & _ & _ & Ou). cbv zeta in Ou. rewrite LP,XE in Ou.
 assert (Row:lin3xb1_mid.midRowC d0 (lin3e570_row.rowIn d0 r0 CR) (lin3e594_prefix.saved d0 r0 CR (S (S (DL+2)))) (lin3e525_tick.sixGap up) fee word).
 { split;[exact Scan|]. split;[rewrite W1;exact Fu|]. rewrite <-Ou. exact (conj edge_route (lin3xf3_root.third_gap n m K Lim)). }
 pose proof (lin3xb1_mid.mid_walkC d0 _ _ _ _ _ [] U w T1 Row) as Up. cbv zeta in Up. rewrite LP,XE in Up. change (dP d0) with up in Up,RL,LP. rewrite edge_sent in Act2. specialize (Up Act2).
 unfold lin3e525_tick.afterCarry in Up. rewrite RL,LP,XE,W1,W2,CX in Up.
 rewrite (@lin3h15_e525_plan.amount_at true) in Up.
 rewrite (lin3xf3_root.third_seen n m) in Far.
 assert (Fr1:freeAtT n FbN U CR [lin3e34_tr.lvOf up (@lin3h15_e504_class.writes true ka CR (S (S (DL+2))),lin3e525_tick.sixGap up,Some fee,Some word)] c).
 { refine (lin3x03_site.free_split n FbN T CR _ c _ _ Far _). cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite EU. reflexivity. }
 assert (FD:lin3h05_origin.first_dateO true ka<=CR) by exact (lin3x03_site.date_early n CR ltac:(clear - K;lia) Lim Over).
 destruct (lin3e673_free.walk_budgetO true n FbN U CR _ c T1 _ FD
   (lin3x03_budget.budget_beforeU n CR ltac:(clear - K;lia) ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr1 Up) as (dst & Run & Fr).
 exists dst. split;[exact Run|]. split;[rewrite <-(lin3xf3_root.third_line n m);exact Fr|rewrite M2;exact New].
Qed.
End Third.
Definition edgeRootAt (n m:nat) : Prop :=
 let ka:=level n in let C:=lin3x03_mid.cutDate m 3 in let X:=(4^Z.of_nat (upperP ka))%Z in
 (forall Q,Q<C -> @rootLimit true ka Q) /\ ~ @rootLimit true ka C /\ lin3xb1_scan.mergePriceL true ka C /\
 (15*(12*Z.of_nat (upperP ka)+16+4*@lin3h15_e505_pay.exitPay true ka C (S (S (2*m+4+2))))<=352*X)%Z /\ S C<lastTurnL ka.
Lemma edge_root_ready n m : 7<=level n -> edgeRootAt n m -> rootReady n (S (lin3x03_mid.cutDate m 3)).
Proof. intros K (Lim & Over & Price & _ & Late). exact (lin3x08_ready.ready_after n (lin3x03_mid.cutDate m 3) K (conj Lim Over) Late). Qed.
End lin3yb1_edge1.

Module lin3yb1_edge2.
(* The slot behind the line's root C = 4m+15 up to 15 A <= 352 X.  It holds one gap, the root's token (lin3xf3_root.thirdRow).
   edge_slot : the gap is 3 mod 4 and X <= gap <= 64 * 4^(Pnx P) (lin3xv7_slot.edge_token).   edge_read : the pass reads it, front FE, growth 1 (lin3xv7_slot.read_gap). *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3e512_turn lin3e20_zone lin3e34_tr lin3e42_fast lin3h15_e505_pay
 lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Definition edgeGap (n m:nat) : N := @lin3h17_e512_turn.refund true (level n) (2*m+4+2).
Theorem edge_slot n m : 7<=level n -> (forall Q,Q<2*(2*m+4+2)+3 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (0<=@lin3h15_e505_pay.exitPay true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2))))%Z ->
 (15*(12*Z.of_nat (upperP (level n))+16+4*@lin3h15_e505_pay.exitPay true (level n) (2*(2*m+4+2)+3) (S (S (2*m+4+2))))<=352*4^Z.of_nat (upperP (level n)))%Z ->
 lin3e105_skel.rN (edgeGap n m)=3 /\ (lin3e93_sweep.p4 (upperP (level n))<=Z.of_N (edgeGap n m)<=64*lin3e93_sweep.p4 (Pnx (upperP (level n))))%Z.
Proof.
 intros K Lim X0 W. set (ka:=level n) in *. set (up:=upperP ka) in *. set (D:=2*m+4+2) in *. set (xC:=@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))) in *.
 assert (R:lin3e42_fast.RegA up) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (P4:up mod 4=0) by (apply Nat.mod_divide;[discriminate|];exists (PK ka+2);unfold up,upperP,Pnx;clear;lia).
 assert (M1:lin3e259_index.markerAt 2 (2*D+1)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 0);clear;lia).
 assert (M2:lin3e259_index.markerAt 2 (2*D+2)=S D) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia).
 pose proof (@lin3h99_price.early_gen true ka (2*D+1) ltac:(lia) ltac:(clear;lia) (Lim (2*D+1) ltac:(clear;lia))) as B1. rewrite M1 in B1.
 pose proof (@lin3h99_price.early_gen true ka (2*D+2) ltac:(lia) ltac:(clear;lia) (Lim (2*D+2) ltac:(clear;lia))) as B2. rewrite M2 in B2.
 assert (Dg:(xC mod 4=3)%Z).
 { assert (Px:_=xC) by exact (lin3xf3_root.third_price n m K). rewrite <-Px. apply (lin3e725_tag.plain_digit _ _ _ _ (lin3xf3_guard.pl0 n K)). clear. lia. }
 pose proof (lin3xv7_slot.edge_token up _ _ xC R P4 B1 B2 X0 Dg W) as Tk. cbv zeta in Tk. destruct Tk as (Bd & V3).
 assert (E:edgeGap n m=Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2)).
 { unfold edgeGap. change (@lin3h17_e512_turn.refund true (level n) (2*m+4+2)) with (Z.to_N (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D))-2)%N. generalize (lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)). clear. intro t. symmetry. apply (Z2N.inj_sub t 2). discriminate. }
 assert (Bd':(lin3e93_sweep.p4 up<=lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2<=64*lin3e93_sweep.p4 (Pnx up))%Z) by exact Bd.
 assert (V3':((lin3e257_div.token up xC (@lin3h16_e507_seq.fee true ka D)-2) mod 4=3)%Z) by exact V3. clear Bd V3.
 pose proof (lin3f27_link.p4_nonneg up) as N0. rewrite E. split;[|rewrite Z2N.id by lia;exact Bd'].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by lia. exact V3'.
Qed.
Theorem edge_read P G : 512<=P -> lin3e105_skel.rN G=3 -> (lin3e93_sweep.p4 P<=Z.of_N G<=64*lin3e93_sweep.p4 (Pnx P))%Z -> lin3xv7_root.readP 1 9 P (fun X=>lin3e20_zone.trailRuns [G] X) lin3f27_link.FE 1.
Proof. intros L G3 Gb y s Y Lim H. exact (lin3xv7_slot.read_gap P G y s L G3 Gb Y Lim H). Qed.
End lin3yb1_edge2.

Module lin3yb1_edge5.
(* At C = 4m+15 a charge of at most 352 X / 15 allows one extra visit to row two. *)
Import Individual62 lin3e221_loop lin3e223_place.
Local Notation upn n := (upperP (level n)).
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation xE N m := (@lin3h15_e505_pay.exitPay true (level N) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))).
Definition edgeR (N m:nat) : Prop := lin3yb1_edge1.edgeRootAt N m /\ (0<=xE N m)%Z.
Theorem edge_part N m : 7<=level N -> rootC (level N)=4*m+15 -> S (rootC (level N))<lastTurnL (level N) ->
 (15*lin3e772_index.chargeAt (upn N) (rootX (level N))<=352*4^Z.of_nat (upn N))%Z -> edgeR N m.
Proof.
 intros K EC Late Hi. set (k:=level N) in *. pose proof (lin3yb1_own.own_over k K) as F. assert (Ec:rootC k=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;lia).
 unfold lin3yb1_root.rootX in Hi. rewrite Ec in *. assert (Odd:lin3x03_mid.cutDate m 3 mod 2=1) by (replace (lin3x03_mid.cutDate m 3) with (1+(2*m+7)*2) by (unfold lin3x03_mid.cutDate;lia);rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (lin3xy3_scan.edge_band k (lin3x03_mid.cutDate m 3) K F Odd Hi) as Pr.
 pose proof (lin3xf3_root.third_price N m K) as Px. rewrite (lin3xf3_num.Dt m) in Px. fold k in Px.
 destruct (lin3xf3_root.third_mark m) as [Mk _]. rewrite (lin3xf3_num.Dt m) in Mk. rewrite Mk,Px in Hi.
 assert (X0:(0<=xE N m)%Z).
 { fold k. rewrite <-Px. destruct (lin3h70_root.bottom_readyL true k (ltac:(clear - K;lia))) as (Vi & _).
   refine (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Vi))))) (lin3e669_align.floor_value _ _ (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) Vi _)). unfold lin3x03_mid.cutDate. clear. lia. }
 split;[|exact X0]. destruct F as (Lim & Over). split;[exact Lim|]. split;[exact Over|]. split;[exact Pr|]. split;[|exact Late].
 fold k. unfold lin3e772_index.chargeAt in Hi. exact Hi.
Qed.
Definition edge3 (k:nat) : Prop := rootT k=3 /\ ~lin3yb1_root.rootPays k /\ (15*lin3e772_index.chargeAt (upperP k) (rootX k)<=352*4^Z.of_nat (upperP k))%Z.
End lin3yb1_edge5.

Module lin3yb1_mroot.
(* The root pays at C or takes a final step to C+1. Only a low charge at C = 4m+15 revisits row two. *)
Import Individual62 lin3r_rules lin3e35_kap lin3e221_loop lin3e223_place lin3e20_zone lin3e34_tr lin3e512_turn.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
Local Opaque lastTurnL lin3e227_upper.tollL lin3e9_unit.AP upperP.
Theorem way_gen n m t G a b B : 7<=level n -> t<=3 -> let C:=lin3x03_mid.cutDate m t in
 lin3h68_root.firstOverL true (level n) C -> S C<lastTurnL (level n) -> (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 @lin3x03_quiet.cutRow true n m t=(markerAt 2 C,G,a,b) -> @lin3yc1_form.visitAt true n C G a b B ->
 forall (FbN:N) X (c:Q*tape),lin3w09_root.callEnd n m FbN X c -> exists dst,c -[tm]->* dst /\ lin3ya7_exit.refusedAt n (S C) (S C/2) (B X) FbN dst.
Proof.
 intros K7 T3 C F Late Room Er Vi FbN X c (T1 & post1 & Fr & Y & W2). pose proof F as (Lim & Over).
 assert (Cp:0<C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 destruct (lin3x03_root.root_quietC n m t T3 ltac:(clear - K7;lia) Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 change (@lin3x03_quiet.quietRow true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) t) with (@lin3x03_quiet.cutRow true n m t) in Far.
 change (2*(2*m+4+2)+t) with C in Far,O,So. rewrite Er in Far.
 assert (Sv:lin3e594_prefix.saved (d0 (level n)) (r0 (level n)) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)) by (apply lin3h90_root.bottom_writesL;[clear - K7;lia|exact Cp]).
 assert (Old:lin3e664_solid.intact (d0 (level n)) (r0 (level n)) C (markerAt 2 C)) by (unfold lin3e664_solid.intact;rewrite Sv;exact So).
 pose proof (lin3x08_ready.ready_min n C K7 F Late) as RR.
 destruct (Vi Old X) as (T0 & z0 & w & Y0 & E0 & Act & Kp).
 assert (Fr0:lin3h07_young.freeAtT n FbN T0 C z0 c3).
 { refine (lin3x03_site.free_split n FbN T1 C _ c3 _ _ Far _). rewrite E0,<-W2. unfold lin3e594_prefix.passGaps. rewrite Sv. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. reflexivity. }
 destruct (lin3x10_root.over_refusal n C K7 _ _ FbN T0 z0 c3 w Y0 RR (lin3x03_site.date_early n C ltac:(clear - K7;lia) Lim Over) Fr0 Act Kp) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
Qed.
Section Miss.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation t := (rootT (level n)).
Local Notation P := (upperP (level n)).
Local Notation x := (lin3yb1_root.rootX (level n)).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Local Notation keeps d := (exists h Br f,lin3ya7_step.rootLaw n m d h Br (f,3)).
Lemma k7 : 7<=k. Proof. lia. Qed.
Lemma over : lin3h68_root.firstOverL true k C. Proof. exact (lin3yb1_own.own_over k k7). Qed.
Lemma big : 2*(8*k+64)<=C. Proof. exact (lin3yb1_own.own_big n z Kz K9). Qed.
Lemma c1 : 1<=C. Proof. pose proof big. lia. Qed.
Lemma cz : C=4*m+12+t /\ t<=3. Proof. exact (conj (lin3yb1_own.own_eq n z Kz K9) (proj2 (lin3yb1_own.own_date n z Kz K9))). Qed.
Lemma day : @lin3yc1_form.rootDay true n m t C. Proof. exact (conj k7 (conj over (conj big cz))). Qed.
Lemma mark_half : S C/2<=C. Proof. pose proof c1. pose proof (Nat.Div0.mul_div_le (S C) 2). lia. Qed.
Lemma dates : lin3x03_mid.cutDate m t=C. Proof. symmetry. exact (proj1 (lin3yb1_own.own_date n z Kz K9)). Qed.
(* The law from the common form *)
Theorem form_law : @lin3yc1_form.rootForm true 1 9 n m t C -> keeps (S C).
Proof.
 intros (G & a & b & Br & f & gr & Er & Vi & Rd & (Gl & Gr) & Pr). pose proof (lin3yb1_own.own_early n z Kz K9) as Er2. assert (Late:S C<lastTurnL k) by lia. exists (S C/2),Br,f.
 split;[exact (lin3x08_ready.ready_min n C k7 over Late)|]. split;[lia|].
 split;[exact (lin3ya7_roots.tags_first n C (S C/2) k7 mark_half Pr)|].
 split;[|exact (lin3ya7_step.foot_read n (S C) (S C/2) Br f gr ltac:(lia)
   ltac:(clear -Gr;lia) (fun _=>Rd))].
 pose proof (way_gen n m t G a b Br k7 (proj2 cz)) as W. cbv zeta in W. rewrite dates in W.
 exact (W over Late (fun q H=>lin3yb1_own.own_room n z Kz K9 K41 q (Nat.lt_le_incl _ _ H)) Er Vi).
Qed.
(* At C we know both the price of the next marker and whether this row pays.
   These determine the visit without inspecting the end of the return. *)
Theorem root_any : keeps (lin3yb1_root.rootS k) \/ lin3yb1_edge5.edge3 k.
Proof.
 pose proof over as (Lim & Over).
 pose proof (lin3yb1_own.own_early n z Kz K9) as Er.
 pose proof cz as (Ec & T3).
 assert (Room:forall q,q<C -> lin3h05_origin.roomAtO true n q).
 { intros q H. exact (lin3yb1_own.own_room n z Kz K9 K41 q (Nat.lt_le_incl _ _ H)). }
 unfold lin3yb1_root.rootS. destruct (lin3yb1_root.pays_dec k) as [Pay|Np].
 { left. do 3 eexists. unfold lin3yb1_root.rootPays in Pay.
   rewrite <-dates in Lim,Over,Pay,Er,Room |- *.
   refine (lin3ya7_roots.law_ordinary n m t T3 ltac:(lia)
     (conj Lim (conj Over (conj Pay _))) Room). clear - Er. lia. }
 pose proof (Nat.div_mod_eq C 2) as D.
 pose proof (Nat.mod_upper_bound C 2 ltac:(discriminate)) as B.
 destruct (Z_le_gt_dec (tollL P) x) as [Paid|Below].
 { assert (Odd:C mod 2=1).
   { destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Ne];[|clear - B Ne;lia].
     exfalso. apply Np. left. unfold lin3yb1_root.rootX in Paid.
     rewrite (proj1 (lin3x10_root.half_even C Ev)) in Paid. exact Paid. }
   left. apply form_law. exact (lin3xx9_root.extra_form n m t C day (conj over (conj Odd (conj Np Paid)))). }
 destruct (Z_lt_le_dec (AP P) x) as [Miss|Cap].
 { left. apply form_law. exact (lin3yc1_miss.miss_form 1 9 (le_n 1)
     (proj1 lin3xv7_root.rok_nine) (proj2 lin3xv7_root.rok_nine) n m t C day (conj Miss (Z.gt_lt _ _ Below))). }
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Ne].
 { left. do 3 eexists. assert (Em:lin3x31_empty.emptyRootAt n m t).
   { unfold lin3x31_empty.emptyRootAt. rewrite dates.
     refine (conj Lim (conj Over (conj (conj Ev Cap) _))). clear - Er. lia. }
   rewrite <-dates in Room |- *. exact (lin3ya7_roots.law_empty n m t k7 ltac:(clear - Ev D Ec T3;lia) Em Room). }
 assert (Odd:C mod 2=1) by (clear - Ne B;lia).
 destruct (Z_le_gt_dec (15*charge P x) (352*scale P)) as [Low|High].
 2: { left. apply form_law. exact (lin3yb1_ladder3.high_form 1 9 n m t C (le_n 1)
       (proj1 lin3xv7_root.rok_nine) (proj2 lin3xv7_root.rok_nine) day Odd Cap (Z.gt_lt _ _ High)). }
 assert (T13:t=1 \/ t=3) by (clear - Odd Ec D T3;lia).
 destruct T13 as [One|Three].
 - left. apply form_law. pose proof day as Dy. pose proof dates as Dt. unfold lin3x03_mid.cutDate in Dt.
   unfold lin3yb1_root.rootX in Cap,Low. rewrite <-Dt,One in Dy,Cap,Low |- *.
   exact (lin3xy3_mid.one_form n m Dy Cap Low).
 - right. exact (conj Three (conj Np Low)).
Qed.
End Miss.
End lin3yb1_mroot.
