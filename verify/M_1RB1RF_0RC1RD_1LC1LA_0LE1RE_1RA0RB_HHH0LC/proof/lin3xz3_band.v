From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e122_to_i44_rear
 e131_to_f79_base e15_to_e17_bval e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows
 e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e516_to_e581_gate e556_to_i44_tape
 e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e84_to_e734_frozen e9_to_e16_pi ex1_to_ya1_cond ex4_to_xp0_read exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep
 h17_to_x17_mark h95_to_xx3_read xe2_to_xy4_adic xw4_to_xw4_even xx3_to_yb1_mslot xy4_to_xz6_num.
From BusyCoq Require BB62 TM.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e93_sweep.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e725_tag lin3f10_guard lin3f27_link lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque valueAt p4.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
(* the strip of a price on S 1 .. S N, by search *)
Fixpoint pick P (y:Z) (N:nat) : nat := match N with 0 => 0 | S M => if Z.leb (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S M)))) then pick P y M else S M end.
Lemma pick_on P y N : (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P 1)<8*scale P)%Z -> (8*scale P<=15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))%Z -> pick P y N<=N /\ lin3xu2_core.onStrip P (S (pick P y N)) y.
Proof.
 intro Lo. induction N as [|N IH];intro Hi.
 - split;[apply le_n|exact (conj Lo Hi)].
 - cbn [pick]. destruct (Z.leb_spec (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))) as [A|A].
   + destruct (IH A) as (L & O). split;[lia|exact O].
   + split;[lia|exact (conj A Hi)].
Qed.
(* Either a strip or a whole train, for the odd case at the root
   and the even case above the root. *)
Local Notation chargeAt := lin3e772_index.chargeAt.
Lemma strip_of P f y : lin3e38_sz.RegSz P -> lin3xz3_num.adicAt P f y ->
 (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z -> (15*chargeAt P y<=512*scale P)%Z -> S (pick P y (P-f-1))+f<=P /\ lin3xu2_core.onStrip P (S (pick P y (P-f-1))) y.
Proof.
 intros Rg adic Ov Up. pose proof (lin3w11_rows.size_pow _ (proj1 Rg)) as S0. destruct (proj1 adic) as (_ & F1 & F2 & _). pose proof (Nat.div_mod_eq P 2).
 pose proof (lin3xz3_num.below_empty P f y adic) as N. change (4^Z.of_nat P)%Z with (scale P) in *.
 destruct (pick_on P y (P-f-1)) as (N1 & O).
 - cbn [lin3xu2_seed.raise]. rewrite lin3e774_residue.scaleS. unfold lin3e775_seed.lowStart,chargeAt. lia.
 - pose proof (lin3xu2_seed.raise_closed (S (S (P-f-1))) P ltac:(lia)) as C. replace (S P-S (S (P-f-1))) with f in C by lia. rewrite lin3e774_residue.scaleS in C.
   unfold lin3e775_seed.lowStart. lia.
 - split;[lia|exact O].
Qed.
(* The price is above AP. A landing supplies a scan at the marked
   position. The same scan works for a strip up to 15A = 512X
   and for a whole train beyond it. Record the resulting tape
   once, before either reader chooses its entrance or margin. *)
Theorem high_visit d r t m f g w u v :
 let P:=dP d in let y:=valueAt d r t m in
 plainRow d r -> m<t -> lin3e42_fast.RegA P -> lin3xu2_seed.windowed P (dh d) y ->
 lin3xz3_num.adicAt P f y -> dh d<f ->
 (dh d<=P-1 -> lin3xw4_visit.landing P y -> lin3xw4_visit.scanned lin3xu2_row.highScan d r t m) ->
 (AP P<y<=9*scale P)%Z -> lin3xv7_root.slotPrice P u v g w ->
 exists B Fr,(forall R,lin3e716_turn.slotWalk d r t m (lin3e525_tick.sixGap P) (Some g) w R (B R)) /\
   forall x0 mg,x0<=1 -> rOK mg -> rOK (mg+1) -> forall side,
   exists n,P+3<=n<=4*P+13 /\ lin3xv7_root.readAt side x0 mg P B Fr n.
Proof.
 intros P y Pl M RA W Ad Hf Scan Price Ok. set (h:=dh d) in *.
 pose proof (proj1 RA) as Rg. pose proof (proj1 Ad) as Fo.
 assert (F2:2*f<=P) by
   (destruct Fo as (_ & _ & Fl & _);pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (proj1 (lin3xw4_res.window_width P h y W)) as H2.
 assert (Ov:(8*scale P+11*Z.of_nat P+95<=y)%Z).
 { pose proof (lin3h78_wide.ap_form P Rg). pose proof (lin3xz3_num.sliver_empty P f y Ad).
   change (4^Z.of_nat P)%Z with (scale P) in *. lia. }
 pose proof (lin3xw4_row.landing_of P y Rg Ov ltac:(change (4^Z.of_nat P)%Z with (scale P);lia)) as Land.
 specialize (Scan ltac:(lia) Land).
 pose proof (lin3xw4_visit.high_slot d r t m (proj1 Pl) Scan) as Sl.
 destruct (Z_le_gt_dec (15*chargeAt P y) (512*scale P)) as [Lo|Hi].
 - destruct (strip_of P f y Rg Ad Ov Lo) as (J2 & On).
   set (i:=pick P y (P-f-1)) in *. assert (J1:h+S i<P) by lia.
   exists (fun R=>lin3xu2_row.highBack P i y g (runsB P w R)),(lin3xv7_root.endF w). split.
   { exact (lin3xw4_visit.strip_walk d r t m H2 W Scan i g J1 On
       (lin3xv7_root.end_enough P g w Rg Ok) w). }
   intros x0 mg X01 R0 R1 side. exists (lin3xv7_root.slotGain side x0 P w). split.
   + destruct side,w;cbn [lin3xv7_root.slotGain lin3xv7_root.endG];lia.
   + exact (lin3xw4_num.deep_slot P f h i y RA (proj1 (proj2 Pl))
       H2 J1 J2 Fo W Sl On x0 mg g w X01 R0 R1 Ok side).
 - apply Z.gt_lt in Hi. pose proof (lin3xx3_deep.deep_numbers P f h y Ad Rg W Hf Sl Hi (proj2 Price)) as Nm.
   exists (fun R=>lin3xu2_row.leanBack P (P-f-1) y g (runsB P w R)),(lin3xv4_read.frontL w). split.
   { exact (lin3xw4_visit.train_walk d r t m H2 W Scan (P-f-1) g ltac:(lia) Hi
       (lin3xx3_deep.all_fell P f y Nm) w). }
   intros x0 mg X01 R0 R1 side. exists (lin3xx3_fall.tailGain side x0 P w). split.
   + destruct side,w;cbn [lin3xx3_fall.tailGain lin3xx3_fall.tailG];lia.
   + destruct (lin3xx3_fall.end_floor P f g w Fo Rg Ok) as (Fe & Se).
     exact (lin3xx3_fall.fall_read x0 P f mg g w X01 Rg Fo R0 R1 Fe Se y Nm side).
Qed.
