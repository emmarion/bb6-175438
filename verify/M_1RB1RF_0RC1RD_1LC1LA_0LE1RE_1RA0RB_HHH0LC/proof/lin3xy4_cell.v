From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e122_to_i44_rear
 e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e516_to_e581_gate e556_to_i44_tape
 e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e9_to_e16_pi ex4_to_xp0_read exi_to_xx3_fit f10_to_f10_stage f57_to_xw7_clock f80_to_xv9_deep
 h17_to_x17_mark h95_to_xx3_read w58_to_xw2_room xe2_to_xy4_adic xu9_to_ya5_site xw8_to_xx5_room xy4_to_xz6_num.
From BusyCoq Require BB62 TM.
From L3 Require lin3xw8b_read lin3b1_jump lin3xx0_root.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e93_sweep.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e725_tag lin3f10_guard lin3f27_link lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Local Notation AP := lin3e9_unit.AP.
(* In the collision cell both entrances read the two frozen words
   together. Only the top rung and the required amount depend on the
   entrance. The same residue argument also covers the root. *)
Import lin3xw2_room.
Lemma rest_div D xx y b c p cc :
 (D | xx)%Z -> (D | b-cc)%Z -> (D | c-cc)%Z ->
 (D | 3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(-15*cc-27*p-42))%Z.
Proof.
 intros Vx Db Dc.
 replace (3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(-15*cc-27*p-42))%Z
   with (xx*(3*(1024*xx-128*(y-b)-32))+3*(b-cc)+12*(c-cc))%Z by ring.
 apply Z.divide_add_r; [apply Z.divide_add_r|]; [apply Z.divide_mul_l|apply Z.divide_mul_r|apply Z.divide_mul_r]; assumption.
Qed.
(* The shorter top rung and its smaller cost cancel in this formula. *)
Lemma need_at P side : lin3e42_fast.RegA P ->
 Z.of_N (needB side (2*P+2))=(8*Z.of_N (lin3b1_jump.LpN (topB side (2*P+2)))-6*Z.of_nat P-4)%Z.
Proof.
 intros (Rg & Ch & _).
 pose proof (lin3xd0_room.bnE_form P Ch ltac:(pose proof (proj1 Rg);lia)).
 pose proof (need_shift (2*P+2) ltac:(lia)). unfold needB,topB. destruct side;lia.
Qed.
Definition clearFee P y b c :=
 let g:=lin3xy4_rest.restForm P y b c in let p:=2*P+2 in
 (0<g)%Z -> forall side,~lin3xw8b_num.thinL P (topB side p) (Z.of_N (needB side p)) (Z.to_N g).
Section Thin.
Variables (k j i P:nat) (y b c:Z).
Hypothesis I : i<=S j.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Hypothesis Ep : P=lin3e38_lvl.PL k (S i).
(* two powers: V = 16 (k + j + 11) *)
Local Notation a0 := (Z.of_nat k+Z.of_nat j+11)%Z.
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation Cc := (lin3e39_inst.cT k i).
Local Notation Kc := (-15*Cc-27*Z.of_nat P-42)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma thin_nums : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z ->
 (0<Kc /\ (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) /\ 0<=8*a0 /\ 2*(8*a0)<=2*Z.of_nat P+5 /\ (2^(2*(8*a0)) | 3*g1+Kc) /\ 12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*(8*a0)))%Z.
Proof.
 intros (Db & Dc).
 pose proof (lin3i43_lean.price_cone k i ltac:(lia)) as [(W1 & W2) P0]. rewrite <-Ep in W1,W2,P0.
 pose proof (lin3xz3_adic.size_low k i K) as Lo. rewrite <-Ep in Lo.
 assert (Thin:(12*lin3xw8b_num.thinF P+4*Kc+5000<2^(16*a0))%Z).
 { destruct (lin3xz3_adic.floors k j i I K J) as ((_ & _ & _ & T) & Sq). rewrite <-Ep in T,Sq.
   rewrite lin3e93_sweep.p4_eq in T. pose proof (lin3xz3_adic.pow_floor k j) as H.
   unfold lin3e774_residue.scale in Sq,H. lia. }
 split;[lia|]. split;[exists (-5*Cc-15*Z.of_nat P-21)%Z;lia|].
 split;[lia|]. split;[lia|]. replace (2*(8*a0))%Z with (16*a0)%Z by ring. split;[|exact Thin].
 assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
 exact (rest_div _ _ _ _ _ _ _ Vx Db Dc).
Qed.
Theorem thin_none : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z ->
 lin3e42_fast.RegA P -> clearFee P y b c.
Proof.
 intros D RA Pos side. destruct (thin_nums D) as (A1 & A2 & A3 & A4 & A5 & A6).
 refine (lin3xy4_rest.thinL_none P _ Kc (8*a0) g1 _ _ A1 A2 A3 _ A5 Pos (need_at P side RA) A6).
 all: unfold topB;destruct side;lia.
Qed.
End Thin.
(* At either front the required amount differs from a multiple of eight
   by -6P-4. Thus the same residue and bound apply to both ladders. *)
Lemma fee_bounds P b c cost g1 n need :
 lin3e42_fast.RegA P -> P mod 4=0 -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c ->
 (0<=cost /\ cost mod 4=0)%Z -> g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-cost)%Z -> (0<g1)%Z ->
 need=(8*Z.of_N (lin3b1_jump.LpN n)-6*Z.of_nat P-4)%Z ->
 ((0<Z.of_N (Z.to_N g1))%Z -> ((Z.of_N (Z.to_N g1)-need) mod 4=1)%Z) /\
 (Z.of_N (Z.to_N g1)<=64*p4 (Pnx P))%Z.
Proof.
 intros RA D4 Yb Zb (Cb & C4) Eg Pos Ne. rewrite Z2N.id by lia.
 destruct (lin3e722_place.good_fee P b c RA D4 Yb Zb) as (Fu & Fr).
 apply (proj1 (lin3xu3_num.rN_of _ 1 ltac:(lia))) in Fr.
 apply Nat.Lcm0.mod_divide in D4. destruct D4 as (zz & Md).
 split;[clear - Fr C4 Ne Md Eg;lia|clear - Cb Eg Fu Pos;lia].
Qed.
(* The root and the higher rows have different dates, but at rung zero
   they leave the same tape, given the price and the two earlier prices. *)
Section Fee.
Variables (P h:nat) (y b c:Z).
Hypothesis RA : lin3e42_fast.RegA P.
Hypothesis D4 : P mod 4=0.
Hypothesis W : lin3xu2_seed.windowed P h y.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P y e a b.
Hypothesis On : lin3xu2_core.onStrip P 0 y.
Hypotheses (Yb:lin3e722_price.earlyPrice P b) (Zb:lin3e722_price.earlyPrice P c).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Local Notation fee := (lin3e271_full.train_cost P b c).
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Hypothesis Thin : clearFee P y b c.
Theorem read_pair gf x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) ->
 lin3e723_intro.priceB P gf -> lin3e723_intro.residueB P gf=3 ->
 lin3xv7_root.slotReads x0 mg P (Some gf) (fun T=>lin3xu2_row.cascadeBack P 0 y fee (runsB P (Some gf) T)).
Proof.
 intros X01 R0 R1 Pb Rb side q s Q1 Q2 Fr.
 destruct (lin3xw4_res.window_width P h y W) as (H2 & H3). pose proof (proj1 (proj1 RA)) as Big.
 destruct (lin3xy4_rest.rest_form P y b c RA (proj1 Yb) (proj1 Zb) ltac:(lia) Hi) as ((v & Ec) & Eg & Pos).
 pose proof (lin3xx7_read.low_fallen P h 0 y RA D4 H2 ltac:(lia) (Nat.le_0_l _) W Sl On) as Fa.
 rewrite Ec in Fa. destruct (lin3xw3_fall.fall_facts _ _ _ _ _ _ _ _ _ Fa) as (_ & _ & _ & All & Tk & T0 & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by (clear;lia). pose proof (need_at P side RA) as Ne.
 destruct (fee_bounds P b c _ g1 _ _ RA D4 Yb Zb (conj (proj1 Cb) C4) Eg Pos Ne) as (Res & Up).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct (lin3xw8b_num.pickL P (topB side (2*P+2)) _ (Z.to_N g1)
   ltac:(unfold topB;destruct side;lia)
   Ne (needB side (2*P+2)) eq_refl Res Up) as [T|Ready].
 - exfalso. exact (Thin Pos side T).
 - rewrite Gg in Ready.
   destruct (lin3xw8b_read.read_pairB side x0 mg P (Z.to_N (v-2))
     (Z.to_N (lin3e775_bill.shortToken P (lin3e775_seed.lowStart P y)-2)) _ gf q s
     X01 ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Ready Pb Rb Q1 Q2 Fr)
     as (o & l & e & S1 & Me & D1).
   exists o,l,e. split;[exact S1|]. split.
   + replace (lin3xv7_root.slotGain side x0 P (Some gf)) with (4*P+12+(if side then 1-x0 else 1))
       by (destruct side;cbn [lin3xv7_root.slotGain lin3xv7_root.endG];lia).
     exact Me.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape.
     cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Fee.
(* From either stack, a price up to AP and past the first threshold
   enters the same two strips. On a positive strip the lowered charge
   is already small. Only at zero can the residue test be needed. *)
Local Notation charge := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Import lin3xu2_core.
Theorem low_visit d r t m g w u v :
 let P:=dP d in let y:=lin3e573_order.valueAt d r t m in
 plainRow d r -> m<t -> lin3e42_fast.RegA P -> lin3xu2_seed.windowed P (dh d) y ->
 lin3xw4_visit.scanned lin3xd0_row.shortScan d r t m ->
 (y<=AP P)%Z -> (352*scale P<15*charge P y)%Z ->
 lin3xv7_root.slotPrice P u v g w -> clearFee P y u v ->
 exists B,(forall R,lin3e716_turn.slotWalk d r t m (lin3e525_tick.sixGap P) (Some g) w R (B R)) /\
   forall x0 mg,x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xv7_root.slotReads x0 mg P w B.
Proof.
 intros P y Pl M RA W Scan Cap Lo Ok Clear. set (h:=dh d) in *.
 pose proof (proj1 RA) as Rg. pose proof (proj1 Rg) as Big.
 destruct (lin3xw4_res.window_width P h y W) as (H2 & H3).
 assert (Hi:(15*charge P y<=480*scale P)%Z).
 { pose proof (lin3h78_wide.ap_form P Rg). unfold lin3e774_residue.scale,charge. lia. }
 destruct (lin3xu9_lift.strip_two P y ltac:(lia) (conj Lo Hi)) as (j & Small & On & At0).
 assert (J:h+j<P) by lia. assert (J2:j<=P/2) by (apply Nat.div_le_lower_bound;lia).
 exists (fun R=>lin3xu2_row.cascadeBack P j y g (runsB P w R)). split.
 { exact (lin3xw4_visit.low_walk d r t m H2 W j g Scan J On
     (lin3xv7_root.end_enough P g w Rg Ok) w). }
 intros x0 mg X01 R0 R1.
 pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xw4_visit.low_slot d r t m (proj1 Pl) Scan) as Sl.
 pose proof (lin3xx7_read.read_slot P h j y RA D4 H2 J J2 W Sl On
   x0 mg g w X01 R0 R1 Ok) as Read.
 destruct w as [gf|];[|exact (Read ltac:(congruence))].
 destruct j as [|j].
 - replace (lowered P 0 y) with y in Read by
     (unfold lowered;cbn [lin3xu2_seed.raise];symmetry;apply Z.sub_0_r).
   destruct (Z_le_gt_dec (150*charge P y) (3999*scale P)) as [L|L].
   + exact (Read (fun _=>L)).
   + destruct Ok as (-> & U & V & _ & Pb & _ & Rb).
     exact (read_pair P h y u v RA D4 W Sl On U V
       (Z.gt_lt _ _ L) (At0 eq_refl) Clear gf x0 mg X01 R0 R1 Pb Rb).
 - apply Read. intros _.
   pose proof (lin3xw4_num.strip_price P j y ltac:(lia) On) as Xl.
   pose proof (lin3e774_residue.scale_pos P). lia.
Qed.
