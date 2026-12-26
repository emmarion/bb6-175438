(* lin3xy3_ladder (stage lin3xy3; hand, foot_small copied from lin3yb1_mlaw.foot_read by work/lin3xy3/gen2.py): THE LADDER AT THE LINE'S ROOT, C = 4m+13, price x at most AP with 352 X < 15 A.
   visit_low  : the contact visit on rung j leaves cascadeBack P j (twin of lin3xu2_root.root_cascade; the route is lin3yb1_mway.way_gen);
   read_rung  : the next pass reads it, front F1, growth 2P+7 (lin3xy3_read.low_read; at C = 1 mod 4 the fee is full and there is no older word);
   foot_small : a reading with growth at most 3P+10 is a lin3ya7_step.rootFoot (no slack);
   rung_of    : x is on rung 0 or 1.   law_ladder : the root law.   No level, no step bound. *)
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

From L3 Require lin3yb1_mway lin3yb1_mread lin3xy3_scan lin3xy3_read lin3ya7_step lin3ya7_roots lin3xv7_num lin3xv7_read lin3xu3_num lin3xu2_seed lin3xu2_enter lin3e775_seed lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3xs6_z_f10_guard lin3xs6_z_x11_rowm lin3e716_iter lin3f27_link lin3i03_meter lin3e714_train lin3xd0_row lin3h78_wide lin3w09_rect lin3e39_sz lin3v13_scan.
Local Open Scope nat_scope.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation backB := lin3yb1_mway.backB.
Local Notation P n := (upperP (level n)).
Local Notation X n := (4^Z.of_nat (upperP (level n)))%Z.
Local Notation firstOverL := lin3h68_root.firstOverL.
(* lin3yb1_mread.readAt with 2P+13 below the limit in the place of 4P+13 *)
Definition readS (P:nat) (B:list run->list run) (f:lin3f27_link.front) (gr:nat) : Prop := forall y s,Pnx P+36<=y -> y+2*P+13<=lin3e714_train.limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf).
Theorem foot_small n CR h Br f gr : h<=CR/2 -> readS (upperP (level n)) Br f gr -> 1<=gr<=3*upperP (level n)+10 -> lin3ya7_step.rootFoot n CR h Br (f,3).
Proof.
 intros Hh Rd Gr mm fr lo hi q s Um Nf G (Lo & Hi) F. unfold lin3ya7_step.footConc in *. unfold lin3xs6_z_x11_rowm.rowGuardM,lin3f27_link.rowGrow in *. unfold lin3ya7_exit.savedAt in F.
 cbv zeta in G. change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)) in *. set (d:=lin3e257_measured.lowD (level n) 3) in *. set (r:=@lin3h15_e504_hist.due true (level n) 0) in *.
 remember (mm-CR) as t eqn:Et. destruct t as [|a];[exfalso;lia|].
 change (lin3e716_iter.savedCount d r CR (CR/2) (S a)) with (lin3e716_iter.savedCount d r CR h (S a)) in *. set (sc:=lin3e716_iter.savedCount d r CR h (S a)) in *.
 destruct G as (_ & _ & L & Ok & Gd & _ & _ & _ & L1 & H1). change (Z.to_nat (9-536870912)) with 0 in L1.
 assert (HP:upperP (level n)<=Pnx (upperP (level n))) by (unfold Pnx;clear;lia).
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3xs6_z_e727_six.funding 9 fb (upperP (level n)) (q+sc) 3 s) by (unfold fb,lin3xs6_z_h97_link.frontS in *;destruct fr;[exact F|exact F|congruence]).
 destruct (lin3xs6_z_v13_scan.rewind_v d r CR (Ok ltac:(lia)) 9%Z CR h (S a) ltac:(lia) (le_n _) Gd fb (q+sc) s ltac:(lia)
   ltac:(change (dP d) with (upperP (level n));fold sc;clear - H1 Hh Hi;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with (upperP (level n)) in M1,Sz. fold sc in Sz.
 assert (Ar:lin3ya8_z_xu3_core.frontX 1 9 (upperP (level n)) y1 e1).
 { unfold lin3ya8_z_xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r CR h)%bool;cbn [lin3xs6_z_v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (Rd y1 e1 ltac:(clear - Sz Lo L1;lia) ltac:(clear - Sz H1 Hh Hi;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Hh;lia|]. split;[clear - Sz;lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.

Section Rung.
Variables (n C j:nat).
Local Notation k := (level n).
Local Notation p := (upperP (level n)).
Local Notation x := (lx (level n) C).
Hypothesis K : 7<=k.
Hypothesis F : firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Hypothesis Cap : (x<=AP p)%Z.
Hypothesis J : k+5+j<p.
Hypothesis On : lin3xu2_core.onStrip p j x.
Lemma cap_at : lin3xy3_scan.capL true k C. Proof. exact (conj Odd Cap). Qed.
Lemma ge_one : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Theorem visit_low g b : lin3e776_enough.enoughSlot p g -> lin3yb1_mway.visitAt n C (sixGap p) (Some g) b (backB (fun q=>lin3xu2_row.cascadeBack q j) p x (Some g) b).
Proof.
 intros Fee _ R. destruct (lin3xy3_scan.short_scanL true k C K F cap_at) as (Scan & LP & RL & New).
 pose proof (lin3xu2_inst.cascade_low k 3 _ _ g (runsB p b R) j ltac:(clear - K;lia) J Scan) as W. cbv zeta in W,LP,RL,New. change (dP (low n)) with p in W,LP,RL.
 rewrite LP in W. specialize (W (lin3yb1_mnum.lx_res k C K F ge_one) On Fee). rewrite RL in W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & ->). split;[exact New|]. reflexivity.
Qed.
Lemma slot_low : exists e a b,lin3xt9_core.ddSlot p x e a b.
Proof.
 destruct (lin3xy3_scan.short_scanL true k C K F cap_at) as (Scan & LP & _). cbv zeta in Scan,LP. set (rs:=saved (low n) (seed n) C (markerAt 2 C)) in *. set (a:=lin3e570_row.rowIn (low n) (seed n) C) in *.
 destruct (lin3h70_root.bottom_readyL true k K) as [V _].
 pose proof (lin3e669_align.floor_value (low n) (seed n) C 0 V ltac:(clear;lia)) as A0. rewrite (lin3xu3_back.value_zero (low n) (seed n) C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo (low n)) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xd0_row.cross_short (low n) a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP (low n))) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by (clear - A0;lia);clear - A0;lia)) as (Bs & u & b & _ & E0 & CD & _).
 change (lin3e41_tow.dP (low n)) with p in CD,LP. rewrite LP in CD.
 eexists. exists u,b. exact (conj E0 CD).
Qed.
Hypothesis J2 : j<=p/2.
Theorem read_rung a : oddSlot p a None -> readS p (backB (fun q=>lin3xu2_row.cascadeBack q j) p x a None) lin3f27_link.F1 (2*p+7).
Proof.
 intros Sa y s Y Lim Fr. destruct (lin3yb1_mnum.lx_nums k C K F ge_one) as (Rg & Ch & M4 & X3 & X0). pose proof (proj1 Rg) as Big.
 destruct Sa as [(g & -> & _ & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & _ & Eb & _)];[|discriminate Eb].
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) (lin3yb1_mnum.lx_res k C K F ge_one)) as W. change (lin3e38_lvl.PL k 1) with p in W.
 pose proof (lin3xy3_read.room_two p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 W X0 Cap slot_low On g Fl Fu Fr3) as Rm.
 destruct (lin3xy3_read.low_read p (k+5) j x Rg Ch M4 X3 ltac:(lia) J J2 W X0 Cap slot_low On 1 9 g 3 y s ltac:(lia) ltac:(lia) Fu Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - replace (y+(2*p+7)) with (y+2*p+6+1) by lia. exact Mg.
 - intro T. exact (D _).
Qed.
End Rung.
Lemma rung_room k j : 7<=k -> j<=1 -> k+5+j<upperP k /\ j<=upperP k/2.
Proof.
 intros K J. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with (upperP k) in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with (upperP k) in S0. split;[lia|]. apply Nat.div_le_lower_bound;lia.
Qed.
Lemma rung_of k C : 7<=k -> firstOverL true k C -> 1<=C -> (lx k C<=AP (upperP k))%Z -> (352*4^Z.of_nat (upperP k)<15*lin3e772_index.chargeAt (upperP k) (lx k C))%Z ->
 exists j,j<=1 /\ lin3xu2_core.onStrip (upperP k) j (lx k C).
Proof.
 intros K F C1 Cap Lo. destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). set (q:=upperP k) in *. pose proof (lin3e38_sz.AP_R q Rg) as AE. pose proof (lin3e38_sz.L_A q Rg) as LA.
 pose proof (lin3e774_residue.scaleS q) as S1. pose proof (proj1 Rg) as B. assert (Sp:lin3e774_residue.scale (S (q-1))=lin3e774_residue.scale q) by (f_equal;lia).
 destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt q (lx k C)) (472*4^Z.of_nat q)) as [H|H];[exists 0|exists 1];(split;[lia|]);
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt in *;cbn [lin3xu2_seed.raise];
 change (4^Z.of_nat q)%Z with (lin3e774_residue.scale q) in *;rewrite ?Sp,?S1;split;lia.
Qed.
Theorem law_ladder n m : let C:=4*m+13 in 7<=level n -> level n<=16*m+43 -> firstOverL true (level n) C -> S C<lin3h92_meter.lastTurnL (level n) -> (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 (lx (level n) C<=AP (P n))%Z -> (352*X n<15*lin3e772_index.chargeAt (P n) (lx (level n) C))%Z ->
 exists h Br,lin3ya7_step.rootLaw n m (S C) h Br (lin3f27_link.F1,3).
Proof.
 intros C K HD F Late Room Cap Lo.
 assert (Odd:C mod 2=1) by exact (lin3x08_plug.odd_one m). assert (C1:1<=C) by (unfold C;lia). assert (EC:lin3x03_mid.cutDate m 1=C) by (unfold lin3x03_mid.cutDate,C;lia).
 destruct (rung_of (level n) C K F C1 Cap Lo) as (j & J1 & On). destruct (rung_room (level n) j K J1) as (J & J2).
 destruct (lin3yb1_mslot.slot_one n m K HD (fun q H=>proj1 F q ltac:(unfold C;lia))) as (a & b & Er & Sa & ->). fold C in Er.
 destruct (lin3yb1_mway.half_mark n C K Odd) as (_ & _ & _ & _ & _ & Hm).
 exists (S C/2),(backB (fun q=>lin3xu2_row.cascadeBack q j) (P n) (lx (level n) C) a None).
 split;[exact (lin3x10_root.ready_any n C K F Late)|]. split;[lia|]. split.
 - rewrite Hm. apply (lin3ya7_roots.tags_first n C _ K);[exact (lin3yb1_mnum.mark_le C C1)|]. intros i I.
   destruct (lin3h70_root.bottom_readyL true (level n) K) as [V _]. pose proof V as (D & _ & Cp & _). pose proof (lin3yb1_mnum.mark_le C C1) as ML.
   exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (low n) (seed n) C i C (markerAt 2 C) D Cp ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) Cap).
 - split.
   + destruct Sa as [(g & Ea & Eb & Ff & En)|(v1 & v2 & gf & _ & Eb & _)];[|discriminate Eb]. subst a.
     pose proof (lin3yb1_mway.way_gen n m 1 (sixGap (P n)) (Some g) None (backB (fun q=>lin3xu2_row.cascadeBack q j) (P n) (lx (level n) C) (Some g) None) K HD ltac:(lia)) as W. cbv zeta in W. rewrite EC in W.
     exact (W F Late Room Er (visit_low n C j K F Odd Cap J On g None En)).
   + apply (foot_small n (S C) (S C/2) _ lin3f27_link.F1 (2*P n+7) (le_n _) (read_rung n C j K F Odd Cap J On J2 a Sa)). lia.
Qed.
