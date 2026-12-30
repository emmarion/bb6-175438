(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot c7_to_e531_head d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e15_to_e17_bval
 e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e407_to_e490_ten e415_to_e415_join
 e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate e540_to_e559_prefix e556_to_i44_tape
 e573_to_e601_four e595_to_e595_mass e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e74_to_e96_ind e764_to_ya6_gone e768_to_ya5_kstop
 e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi ex1_to_ya1_cond ex4_to_xp0_read exi_to_xx3_fit f10_to_f10_stage
 f57_to_xw7_clock f80_to_xv9_deep h17_to_x17_mark h90_to_h90_root h95_to_xx3_read i38_to_x03_budget x32_to_yb1_grow5 xb1_to_xy3_scan xx3_to_yb1_mslot xy4_to_xz6_num.
From L3 Require lin3xy4_cell lin3xz3_band.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.

Module lin3yb1_mway.
(* The root has a high scan at its final marker and a price
   in the same window as every other row. *)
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
Local Notation lx := lin3yb1_mnum.lx.
Local Notation pastX := lin3xw4_visit.landing.
Section Miss.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation m := (markerAt 2 C).
Local Notation x := (lx (level n) C).
Hypothesis K : 6<=k.
Hypothesis F : lin3h68_root.firstOverL LINE_ k C.
Hypothesis C1 : 1<=C.
Lemma scan_past : pastX P x -> lin3xw4_visit.scanned lin3xu2_row.highScan d r C m.
Proof.
 intro Ps. destruct (lin3h70_root.bottom_readyL LINE_ k ltac:(clear - K;lia)) as [V Rap].
 pose proof (lin3e38_win.P2_ka k ltac:(clear - K;lia)) as Size. change (Pnx (PK k)) with P in Size.
 refine (lin3xw4_visit.high_scan d r C m V Rap (lin3e669_align.marker_bound C)
   (lin3e679_cfz.bottom_wide k (lin3r_rules.le_4_6 _ K))
   _ _ (lin3yb1_mnum.lx_res k C K F C1) Ps).
 - change (dh d) with (k+5). change (dP d) with P. clear - Size. lia.
 - intros i I. exact (lin3h70_root.land_at LINE_ k C ltac:(clear - K;lia) F i (Nat.lt_le_incl _ _ I)).
Qed.
Lemma root_window : lin3xu2_seed.windowed P (k+5) x.
Proof. exact (lin3xu2_enter.windowed_root k x ltac:(lia) (lin3yb1_mnum.lx_res k C K F C1)). Qed.
End Miss.
End Mass.
End lin3yb1_mway.

Module lin3yc1_miss.
(* At odd dates up to 9X the fee opens a strip or a whole train.
   At higher prices or even dates, the original gap pays for the
   descent and its remainder pays for reading. *)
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
Lemma k6 : 6<=k. Proof. exact (proj1 Day). Qed.
Lemma over : lin3h68_root.firstOverL LINE_ k C. Proof. exact (proj1 (proj2 Day)). Qed.
Lemma big : 2*(8*k+64)<=C. Proof. exact (proj1 (proj2 (proj2 Day))). Qed.
Lemma cz : C=4*m+12+t /\ t<=3. Proof. exact (proj2 (proj2 (proj2 Day))). Qed.
Lemma c1 : 1<=C. Proof. pose proof big. lia. Qed.
Lemma root_adic : lin3xz3_num.adicAt P (ff k) x.
Proof.
 pose proof k6 as K. pose proof big as B.
 refine (lin3xz3_adic.value_adicAt k 0 0 ltac:(lia) ltac:(lia) ltac:(lia) (d0 k) (r0 k) C (markerAt 2 C)
   (lin3xx0_contact.t1 k ltac:(lia)) eq_refl eq_refl eq_refl (lin3yb1_mnum.mark_le C c1) _).
 rewrite (lin3yb1_mnum.mark_gap C c1). change (2^Z.of_nat 0)%Z with 1%Z.
 pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia.
Qed.
Lemma lean_law : (AP P<x<tollL P)%Z -> (C mod 2=1 -> (867*X<=100*x)%Z) ->
 rootForm h mg n m t C.
Proof.
 intros Pr Cost. pose proof k6 as K. pose proof (proj1 over) as Limit. destruct cz as (E & T).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3i43_rslot.root_slot n m t ltac:(lia) T (Limit (4*m+11+t) ltac:(lia))) as (Ok & Tag).
 assert (Slot:let '(j,G,a,b):=lin3x03_quiet.cutRow n m t in
    j=markerAt 2 C /\ lin3xx4_read.gapBound P x (j,G,a,b)).
 { destruct (@lin3i43_rslot.cut_shapes LINE_ n m ltac:(lia)) as (Z & A & B & D).
   pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   destruct t as [|[|[|[|t0]]]];[rewrite Z|rewrite A|rewrite B|rewrite D|exfalso;lia].
   - split;[f_equal;lia|exact I].
   - split;[f_equal;lia|apply Cost;lia].
   - split;[f_equal;lia|]. apply (lin3xt2_even.middle_big P _ RA).
     exact (lin3h99_price.early_price k (4*m+13) ltac:(lia) ltac:(lia) (Limit (4*m+13) ltac:(lia))).
   - split;[f_equal;lia|apply Cost;lia]. }
 destruct (lin3x03_quiet.cutRow n m t) as [[[j G] a] b] eqn:Fields. destruct Slot as (-> & Src).
 destruct (lin3xx4_read.gap_fits P (ff k) x _ (proj1 RA) (proj1 root_adic) Pr
    Ok (f_equal snd Tag) Src) as (Rest & W).
 destruct (lin3h70_root.bottom_readyL LINE_ k ltac:(lia)) as (_ & Rp).
 destruct (lin3xx4_read.lean_visit (d0 k) (r0 k) C (markerAt 2 C) (ff k) G a b
   (lin3e735_plain.plain_root LINE_ k ltac:(lia)) Rp (lin3e669_align.marker_bound C)
   (fun i I=>lin3h70_root.land_at LINE_ k C ltac:(lia) over i (Nat.lt_le_incl _ _ I))
   (lin3e695_base.root_lined k ltac:(lia)) (lin3yb1_mnum.lx_res k C K over c1)
   Pr root_adic Rest W) as (B & Turn & Read).
 destruct (Read h mg H1 Ok0 Ok1 false) as (gr & Gr & Rd).
 exact (lin3yc1_form.form_from h mg n m t C _ _ _ B _ gr Fields Turn Rd Gr
   (lin3x10_mergeroot.prices_before n C ltac:(lia) (proj2 Pr))).
Qed.
(* The odd date *)
Section Odd.
Hypothesis Odd : C mod 2=1.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma odd_row : exists g b,
 lin3x03_quiet.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,Some g,b) /\
 lin3xv7_root.slotPrice P (lx k (C-2)) (lx k (C-1)) g b.
Proof.
 clear H1 Ok0 Ok1 Pr. pose proof k6 as K. destruct cz as (E & T).
 pose proof (proj1 over) as Limit.
 assert (Early:forall q,2<=q<C -> lin3e722_price.earlyPrice P (lx k q)).
 { intros q Q. exact (lin3h99_price.early_price k q ltac:(lia) (proj1 Q) (Limit q (proj2 Q))). }
 destruct (lin3i43_rslot.root_slot n m t ltac:(lia) T (Limit (4*m+11+t) ltac:(lia))) as (Ok & Tag).
 destruct (@lin3i43_rslot.cut_shapes LINE_ n m ltac:(lia)) as (_ & A & _ & B).
 pose proof (Nat.div_mod_eq C 2). assert (T13:t=1 \/ t=3) by lia.
 destruct T13 as [T1|T3].
 - rewrite T1,A in Ok,Tag|-*. replace C with (4*m+13) by lia.
   do 2 eexists. split;[reflexivity|].
   destruct Ok as (_ & _ & _ & Fee).
   exact (lin3xv7_root.held_end P _ _ (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))
     (@lin3h18_call.refund_rich LINE_ k (2*m+4) ltac:(lia) (Limit (2*(2*m+4)+3) ltac:(lia)))
     (proj1 (Early (4*m+12) ltac:(lia))) (proj2 Fee) (f_equal snd Tag)).
 - rewrite T3,B in Ok|-*. replace C with (4*m+15) by lia.
   replace (4*m+15-2) with (4*m+13) by lia. replace (4*m+15-1) with (4*m+14) by lia.
   destruct Ok as (_ & _ & Pair). do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
   split;[apply Early;lia|]. split;[apply Early;lia|exact Pair].
Qed.
Theorem odd_law : rootForm h mg n m t C.
Proof.
 pose proof (lin3x10_mergeroot.prices_before n C ltac:(pose proof k6;lia) (proj2 Pr)) as Prices.
 pose proof k6 as K. pose proof root_adic as Ad. set (f:=ff k) in *.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA.
 change (lin3e38_lvl.PL k 1) with P in RA.
 destruct odd_row as (g & b & Er & Sa).
 destruct (Z_le_gt_dec x (9*X)) as [H9|H9].
 - assert (Hf:k+5<f) by (unfold f,ff,lin3xz3_adic.floorR;lia).
   assert (M:markerAt 2 C<C) by
     (unfold lin3e259_index.markerAt;pose proof big;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
   destruct (lin3xz3_band.high_visit (d0 k) (r0 k) C (markerAt 2 C) f g b _ _
     (lin3e735_plain.plain_root LINE_ k ltac:(lia)) M RA (lin3yb1_mway.root_window n C K over c1)
     Ad Hf (fun _=>lin3yb1_mway.scan_past n C K over c1) (conj (proj1 Pr) H9) Sa)
     as (B & Fr & Turn & Read).
   destruct (Read h mg H1 Ok0 Ok1 false) as (gr & Gr & Rd).
   exact (lin3yc1_form.form_from h mg n m t C _ _ _ B Fr gr Er (fun _=>Turn) Rd Gr Prices).
 - apply (lean_law Pr). intros _. pose proof (lin3e774_residue.scale_pos P). lia.
Qed.
End Odd.
Theorem miss_form : (AP P<x<tollL P)%Z -> rootForm h mg n m t C.
Proof.
 intro Pr. destruct (Nat.eq_dec (C mod 2) 1) as [O|O];[exact (odd_law O Pr)|].
 exact (lean_law Pr (fun E=>False_ind _ (O E))).
Qed.
End Miss.
End Mass.
End lin3yc1_miss.

Module lin3xx9_root.
(* At either root the climber may pay only at the extra marker: C odd, no payment on the old markers, toll <= price of marker j = (C+1)/2 at date C. One climb past all j markers, one paid unit put under them, the root row starts at S C with j markers.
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
Local Notation upn n := (upperP (level n)).
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation r0 n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Import lin3e696_last lin3e669_align lin3e669_place lin3e716_rear.
Section End_.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Hypothesis K : 6<=k.
Hypothesis E : extraAt LINE_ k C.
Hypothesis Big : 2*(8*k+64)<=C.
Theorem extra_end y : y<=limit P -> lin3e717_paid.endBounds P y (Z.to_N (valueAt (d0 n) (r0 n) C (markerAt 2 C)-tollL P)).
Proof.
 intro Y. destruct (extra_half LINE_ k C E) as (O & J). pose proof (Nat.div_mod_eq C 2) as Cc.
 set (j:=markerAt 2 C) in *. set (x:=valueAt (d0 n) (r0 n) C j).
 pose proof (proj2 E) as T. change (tollL P<=x)%Z in T.
 pose proof (lin3e735_plain.plain_root LINE_ k ltac:(clear - K;lia)) as Pl. destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V Rap]. pose proof V as (D & _).
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as L. change (lin3e38_sz.RegSz P) in L.
 pose proof (lin3e38_sz.L_A P L) as G.
 pose proof (lin3xw7_clock.clear_mark (d0 n) (r0 n) k 0 C j y
   ltac:(lia) ltac:(lia) eq_refl eq_refl eq_refl D ltac:(lia) ltac:(change (2^0) with 1;lia) Y) as Cl.
 change (64*lin3e111_marg.BQ y<=x-tollL P \/ 64*lin3e111_marg.BQ y<=tollL P-x)%Z in Cl.
 apply lin3e717_paid.end_form.
 - pose proof (lin3e717_cap.mark_across (d0 n) (r0 n) C (C/2) D ltac:(lia)) as Ma. rewrite <-J in Ma. fold x in Ma.
   pose proof (proj2 (extra_bounds LINE_ k C V E (C/2) ltac:(fold j;lia))) as La.
   change (valueAt (d0 n) (r0 n) C (C/2)<=AP P)%Z in La.
   pose proof (lin3e669_align.floor_value _ _ (C-1) (C/2) V ltac:(lia)) as Fl. pose proof (proj1 (proj2 (proj2 (proj2 D)))) as D0.
   rewrite (lin3e38_sz.AP_R _ L) in La. unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. rewrite lin3e93_sweep.p4_eq. lia.
 - pose proof (lin3e725_tag.plain_digit _ _ C j Pl ltac:(lia)) as Dg. fold x in Dg. pose proof (lin3e717_paid.toll_digit k ((lin3r_rules.le_4_6 _ K))) as F. lia.
Qed.
End End_.
(* At the extra marker a paid unit is installed before the old slot. *)
Theorem extra_form h mg n m t C : h<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3yc1_form.rootDay n m t C -> extraAt LINE_ (level n) C -> lin3yc1_form.rootForm h mg n m t C.
Proof.
 intros H R0 R1 Day E. pose proof Day as (K & F & Big & Ec & T3).
 pose proof (proj1 (extra_half LINE_ (level n) C E)) as O.
 destruct (lin3yc1_miss.odd_row n m t C Day O) as (g & b & Er & _).
 set (v:=lin3x03_quiet.cutRow n m t).
 destruct (lin3i43_rslot.root_slot n m t ltac:(lia) T3 (proj1 F (4*m+11+t) ltac:(lia))) as [Sl Fr].
 pose proof (proj1 (lin3e38_lvl.regPL (level n) 1 ltac:(lia))) as L. change (976<=upn n) in L.
 pose proof (lin3ya4_miss1.paid_near h mg (upn n) v _ (lin3i43_rslot.slotFront t) H R0 R1
   ltac:(lia) Sl Fr (extra_end n C K E Big)) as Rd.
 refine (lin3yc1_form.form_from h mg n m t C _ _ _ _ _ _ Er _ Rd _ _).
 - intros So R. unfold v. rewrite Er.
   set (d:=d0 n). set (r:=r0 n). set (j:=markerAt 2 C).
   pose proof (proj1 (lin3h70_root.bottom_readyL LINE_ (level n) ltac:(lia))) as V.
   destruct (lin3e664_prefix.landed_prefix d r C j V (extra_bounds LINE_ _ _ V E)
     (fun i I=>lin3h70_root.land_at LINE_ (level n) C ltac:(lia) F i (Nat.lt_le_incl _ _ I)))
     as (Steps & New).
   set (T:=slotRuns (upn n) (j,lin3e525_tick.sixGap (upn n),Some g,b) R).
   pose proof (install_any d r C j (proj1 V) So (marker_bound C) Steps (proj2 E)) as Unit.
   do 2 eexists. split.
   + refine (lin3v09_root.walk_tail _ _ _ _ _ _ _ _ _ (lin3x08_tick.goes_walk _ _ _ _ T Unit)).
     cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity.
   + exact (keep_paid d r C j T New).
 - pose proof (lin3ya4_miss1.slotG_le h (upn n) v). lia.
 - rewrite lin3x10_mergeroot.half_marker. intros i I.
   exact (proj2 (extra_bounds LINE_ _ _ (proj1 (lin3h70_root.bottom_readyL LINE_ (level n) ltac:(lia))) E i I)).
Qed.
End Mass.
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
Definition first_dec b k C : {lin3h68_root.rootFirstL b k C}+{~lin3h68_root.rootFirstL b k C}.
Proof.
 unfold lin3h68_root.rootFirstL. cbv zeta.
 set (x:=lin3e570_row.rowPrice _ _ _). set (P:=dP (d0 k)).
 destruct (Z_le_dec (tollL P) x) as [A|A];[left;left;exact A|].
 destruct (Nat.eq_dec (C mod 2) 1) as [B|B];[|right;tauto].
 destruct (Z_lt_dec (AP P) x) as [D|D];[left;right;exact (conj B D)|right;tauto].
Defined.
Definition pays_dec k : {rootPays k}+{~rootPays k} := first_dec true k (rootC k).
Definition rootS (k:nat) : nat := if pays_dec k then rootC k else S (rootC k).
Lemma start_range k : rootC k<=rootS k<=S (rootC k).
Proof. unfold rootS. destruct (pays_dec k);lia. Qed.
End lin3yb1_root.

Module lin3xy3_slot.
(* On either tape, the second quiet row is still readable after a
   contact at the first row up to six times the scale. *)
Import Znumtheory Zpow_facts lin3e38_fin lin3e35_kap lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3h15_e505_step
 lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due LINE_ ka 0).
Local Notation C := (4*m+13).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 6<=ka.
Hypothesis Lim : forall Q, Q<C -> RLt ka Q.
Hypothesis Low : (x0<=6*4^Z.of_nat P0)%Z.
Lemma wide_contact : (0<=x0<=11*4^Z.of_nat P0 /\ x0 mod 4=3)%Z.
Proof.
 pose proof (lin3e735_plain.plain_root LINE_ ka ltac:(lia)) as Pl.
 assert (J:markerAt 2 C<C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 split;[|exact (lin3e725_tag.plain_digit _ _ C _ Pl J)].
 pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) (proj1 Pl) ltac:(lia)) as H.
 change (lo2K ka<=x0)%Z in H. unfold lo2K in H. lia.
Qed.
Theorem line_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_quiet.cutRow n m 2) /\ lin3i42_link.botG (FE,3) (lin3x03_quiet.cutRow n m 2)=(F1,3).
Proof.
 destruct (@lin3i43_rslot.cut_shapes LINE_ n m ltac:(lia)) as (_ & _ & W & _). rewrite W.
 split;[|reflexivity].
 pose proof (lin3i43_rslot.reg_rootG ka ltac:(lia)) as Rg. pose proof (lin3i43_rslot.four_rootG ka) as F4.
 pose proof (@lin3i43_rslot.root_refund LINE_ ka m ltac:(lia) (Lim (4*m+11) ltac:(lia))) as Zr.
 pose proof (@lin3h99_price.early_price LINE_ ka (4*m+12) ltac:(lia) ltac:(lia) (Lim (4*m+12) ltac:(lia))) as A0.
 destruct wide_contact as (B & M).
 exact (lin3xv5_poly.word_slot P0 _ _ _ _ Rg F4 A0 B M (lin3xv5_poly.gap_of_token _ _ Zr)).
Qed.
End Line.
End Mass.
End lin3xy3_slot.

Module lin3yb1_ladder3.
(* At an odd root date with y ≤ AP and 352 X < 15 A, use the
   two preceding prices and the same low strip as an upper row. *)
Import Znumtheory Zpow_facts lin3r_rules lin3e9_unit lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3e35_kap.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Local Notation lx := lin3yb1_mnum.lx.
Local Notation P n := (upperP (level n)).
Local Notation X n := (4^Z.of_nat (upperP (level n)))%Z.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation AP := lin3e9_unit.AP.
(* At the root use index zero. The same lower bound on C covers
   both earlier dates, for either value of C modulo four. *)
Lemma fee_clear k C : 6<=k -> 2*(8*k+64)<=C ->
 let p:=upperP k in lin3e42_fast.RegA p ->
 lin3xy4_cell.clearFee p (lx k C) (lx k (C-2)) (lx k (C-1)).
Proof.
 intros K Big p RA.
 refine (lin3xy4_cell.thin_none k 0 0 p _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) eq_refl _ RA).
 assert (Both:forall u,C<=u+2 ->
   (2^(16*(Z.of_nat k+Z.of_nat 0+11)) | lx k u-lin3e39_inst.cT k 0)%Z).
 { intros u U. refine (lin3xz3_adic.marked k 0 0 ltac:(lia) ltac:(lia) _ _ u (markerAt 2 u)
     (lin3xx0_contact.t1 k ltac:(lia)) eq_refl eq_refl (lin3yb1_mnum.mark_le u ltac:(lia)) _).
   rewrite lin3yb1_mnum.mark_gap by lia. change (2^Z.of_nat 0)%Z with 1%Z.
   pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia. }
 split;apply Both;lia.
Qed.
Lemma prices_low n C : 6<=level n -> (lx (level n) C<=AP (P n))%Z ->
 forall i,i<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C i<=AP (P n))%Z.
Proof.
 intros K Cap i I. rewrite lin3x10_mergeroot.half_marker in I.
 exact (lin3e719_init.prices_under LINE_ (level n) C ltac:(lia) Cap i (Nat.lt_le_incl _ _ I)).
Qed.
Theorem high_form h mg n m t C : h<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3yc1_form.rootDay n m t C -> C mod 2=1 ->
 (lx (level n) C<=AP (P n))%Z -> (352*X n<15*charge (P n) (lx (level n) C))%Z -> lin3yc1_form.rootForm h mg n m t C.
Proof.
 intros H1 Ok0 Ok1 Day Odd Cap Lo.
 pose proof Day as (K & F & Big & _). assert (C1:1<=C) by lia.
 destruct (lin3yc1_miss.odd_row n m t C Day Odd) as (g & b & Fields & Ok).
 pose proof (lin3yb1_mway.root_window n C K F C1) as Win.
 pose proof (lin3e42_fast.regA_PL (level n) 1 ltac:(lia)) as RA.
 change (lin3e38_lvl.PL (level n) 1) with (P n) in RA.
 assert (M:markerAt 2 C<C) by
   (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 destruct (lin3xy4_cell.low_visit (low n) (seed n) C (markerAt 2 C) g b _ _
   (lin3e735_plain.plain_root LINE_ (level n) ltac:(lia)) M RA Win
   (lin3x08_tick.short_scanL LINE_ (level n) C ltac:(lia) F Cap) Cap Lo
   Ok (fee_clear (level n) C K Big RA)) as (B & Turn & Read).
 refine (lin3yc1_form.form_from h mg n m t C _ _ _ B (lin3xv7_root.endF b)
   (lin3xv7_root.endG h (P n) b) Fields (fun _=>Turn) (Read h mg H1 Ok0 Ok1 false)
   _ (prices_low n C K Cap)).
 unfold lin3xv7_root.endG. destruct b;lia.
Qed.
End Mass.
End lin3yb1_ladder3.

Module lin3xy3_mid.
(* On either tape, one occupied turn at 4m+13 merges the held fee
   into the word of the second quiet row. *)
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e288_reserve.
Local Open Scope nat_scope.
Section One.
Context {LINE_ : lin3h15_base.Line}.
Variables (h:nat) (mg:Z) (n m C:nat).
Local Notation k := (level n).
Local Notation P := (upperP k).
Local Notation lx := (@lin3yb1_mnum.lx LINE_ k).
Local Notation row t := (@lin3x03_quiet.cutRow LINE_ n m t).
Local Notation F1 := lin3f27_link.F1.
Local Notation G := (@lin3h17_e512_turn.refund LINE_ k (2*m+4)).
Local Notation a := (lx (4*m+12)).
Theorem one_form : h<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 @lin3yc1_form.rootDay LINE_ n m 1 C -> (lx C<=lin3e9_unit.AP P)%Z ->
 (15*lin3e772_index.chargeAt P (lx C)<=352*4^Z.of_nat P)%Z ->
 @lin3yc1_form.rootForm LINE_ h mg n m 1 C.
Proof.
 intros H1 R0 R1 (K & F & _ & Ec & _) Cap Hi.
 assert (E:C=4*m+13) by lia.
 assert (O:C mod 2=1).
 { replace C with (1+(2*m+6)*2) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
 destruct (@lin3i43_rslot.cut_shapes LINE_ n m ltac:(lia)) as (_ & Er & Next & _).
 rewrite <-E in Er,Next.
 pose proof (proj1 (@lin3h99_price.early_price LINE_ k (4*m+12) ltac:(lia) ltac:(lia)
   (proj1 F (4*m+12) ltac:(lia)))) as Pos.
 pose proof (@lin3h18_call.refund_rich LINE_ k (2*m+4) ltac:(lia)
   (proj1 F (2*(2*m+4)+3) ltac:(lia))) as Rich.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as R. change (lin3e38_sz.RegSz P) in R.
 assert (Hg:(4100<=hold P G a)%N).
 { pose proof (lin3xu3_num.hold_big P G a R Rich Pos).
   pose proof (lin3e38_sz.A_big P R) as Big. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in Big. nia. }
 pose proof (lin3xf3_root.edge_band LINE_ k C K F O Hi) as Pr.
 assert (Low:(lx C<=6*4^Z.of_nat P)%Z) by (unfold lin3e772_index.chargeAt in Hi;lia).
 pose proof (proj1 F) as Lim. rewrite E in Lim,Low.
 destruct (@lin3xy3_slot.line_slot LINE_ n m K Lim Low) as [Sl Fr].
 refine (@lin3yc1_form.form_from LINE_ h mg n m 1 C _ _ _ (lin3e729_slots.slotRuns P (row 2))
   F1 (lin3ya4_miss1.slotG h P (row 2)) Er _ _ _ (lin3yb1_ladder3.prices_low n C K Cap)).
 - intros _ U. destruct (lin3ya6_mid.mid_walk LINE_ k C G a [] U
     ltac:(lia) F Pr Rich Pos Hg) as (Act & So).
   do 2 eexists. split;[exact Act|]. rewrite Next.
   exact (lin3e716_fields.root_kept _ _ _ _ _ _ _ U So).
 - intros y s Y L. exact (lin3ya4_miss1.slot_near h mg P (row 2) F1 H1 R0 R1
     ltac:(pose proof (proj1 R);lia) Sl Fr y s Y ltac:(lia)).
 - pose proof (lin3ya4_miss1.slotG_le h P (row 2)).
   pose proof (lin3ya4_miss1.slotG_ge h P (row 2) F1 Fr ltac:(discriminate)). lia.
Qed.
End One.
End lin3xy3_mid.

Module lin3ya6_miss9.
(* Once payment on the old markers fails, one placement either
   finishes the root or calls row two. The empty slot gains a marker. *)
Import lin3e221_loop lin3e223_place lin3e227_upper lin3e259_index lin3e257_measured.
Local Notation AP := lin3e9_unit.AP.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Local Opaque lin3e227_upper.tollL upperP lin3e9_unit.AP.
Section Miss.
Context {LINE_ : lin3h15_base.Line}.
Theorem empty_form h mg n m t C :
 let k:=level n in let P:=upperP k in let j:=markerAt 2 C in
 let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due LINE_ k 0 in
 h<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> 6<=k ->
 C=4*m+12+t -> t<=3 -> lin3h68_root.firstOverL LINE_ k C -> lin3h68_root.rootEmptyL LINE_ k C ->
 lin3yc1_form.rootForm h mg n m t C.
Proof.
 intros k P j d r H R0 R1 K Ec T F E.
 destruct (lin3x31_guard.empty_slot LINE_ n m t C ltac:(unfold k in K;lia) Ec T F E)
   as ((G & b & Slot) & Bg & Ft). rewrite Slot in Bg,Ft. pose proof (proj2 E) as Cap.
 set (w:=lin3v15_empty.heldRow LINE_ k C (j,G,None,b)).
 set (f:=lin3x31_line.emptyFront t).
 exists (S j). exists G,(@None N),b,(lin3e729_slots.slotRuns P w),f,(lin3ya4_miss1.slotG h P w).
 fold k P j. split;[lia|]. split;[exact Slot|]. split.
 - intros Fu Old R T1 Eq. change (T1=R) in Eq. subst T1.
   pose proof (proj1 (lin3h70_root.bottom_readyL LINE_ k ltac:(lia))) as V.
   pose proof (lin3e669_align.marker_bound C) as J.
   destruct (lin3e670_full.full_price d r C j V J Cap
     (lin3h70_root.land_at LINE_ k C ltac:(lia) F)) as (Pay & Next).
   destruct (lin3e716_empty.extra_kept d r C j G b R (proj1 V) Old J Pay
     ltac:(apply lin3e558_quiet.give_stock;destruct b;exact Fu) Next) as (z & Act & New).
   exists z,R. exact (conj (lin3x08_tick.goes_walk _ _ _ _ R Act) New).
 - split.
   + pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as L. change (976<=P) in L.
     intros y s Y Lim En. exact (lin3ya4_miss1.slot_near h mg P w f H R0 R1 ltac:(lia) Bg Ft y s Y ltac:(lia) En).
   + split;[discriminate|]. pose proof (lin3ya4_miss1.slotG_ge h P w f Ft
       ltac:(unfold f,lin3x31_line.emptyFront;destruct (t=?0);discriminate)).
     pose proof (lin3ya4_miss1.slotG_le h P w).
     split;[lia|]. split;[lia|]. intros i I. exact (lin3e719_init.prices_under LINE_ k C ltac:(lia) Cap i ltac:(lia)).
Qed.
(* The row above the root supplies precisely the amount computed at
   this third slot. Then the common edge walk leaves one refund. *)
Theorem call_form h mg n m C :
 let k:=level n in let P:=upperP k in let x:=@lin3yb1_mnum.lx LINE_ k C in
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3yc1_form.rootDay n m 3 C -> (x<=AP P)%Z -> (15*charge P x<=352*scale P)%Z ->
 lin3yc1_form.rootTurn true h mg n m 3 C.
Proof.
 intros k P x R0 R1 (K & F & _ & Ec & _) Cap Low.
 assert (E:C=2*(2*m+4+2)+3) by lia.
 assert (M:markerAt 2 C=S (S (2*m+4+2))) by (unfold markerAt;symmetry;apply (Nat.div_unique _ 2 _ 0);lia).
 pose proof (lin3xf3_root.third_row LINE_ k m) as Slot. rewrite <-M in Slot.
 exists (markerAt 2 C). do 3 eexists.
 exists (fun X=>lin3e20_zone.trailRuns [@lin3h17_e512_turn.refund LINE_ k (2*m+4+2)] X),lin3f27_link.FE,1.
 split;[lia|]. split;[exact Slot|]. split.
 - intros Fu _ B T Call.
   unfold lin3yc1_form.rowUse in Call. cbv zeta in Call.
   unfold x in Low. rewrite E in F,Low |- *.
   refine (lin3xf3_root.edge_walk LINE_ k m B T K F Low (proj2 Fu) _).
   fold k in Call.
   rewrite <-(@lin3h52_chain.over_amountL LINE_ k (S m) ltac:(lia) ltac:(apply (proj1 F);lia)) in Call.
   unfold lin3h52_root.amtD in Call.
   replace (2*S m+4) with (2*m+4+2) in Call by lia.
   replace (2*m+4+2-2) with (2*m+4) in Call by lia. exact Call.
 - split;[exact (lin3xv7_slot.read_refund LINE_ k C (2*m+4+2) h mg K ltac:(lia) E F Low R0 R1)|].
   split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros i I. exact (lin3e719_init.prices_under LINE_ k C ltac:(lia) Cap i ltac:(lia)).
Qed.
Theorem root_split h mg n m t C : let k:=level n in let P:=upperP k in let x:=@lin3yb1_mnum.lx LINE_ k C in
 h<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3yc1_form.rootDay n m t C -> ~lin3h68_root.rootFirstL LINE_ k C ->
 lin3yc1_form.rootForm h mg n m t C \/
 (t=3 /\ (15*charge P x<=352*scale P)%Z /\ lin3yc1_form.rootTurn true h mg n m t C).
Proof.
 intros k P x H R0 R1 Day Np.
 destruct (Z_le_gt_dec (tollL P) x) as [Paid|Below].
 { left. exact (lin3xx9_root.extra_form h mg n m t C H R0 R1 Day (conj Np Paid)). }
 destruct (Z_lt_le_dec (AP P) x) as [Miss|Cap].
 { left. exact (lin3yc1_miss.miss_form h mg H R0 R1 n m t C Day (conj Miss (Z.gt_lt _ _ Below))). }
 pose proof Day as (K & F & _ & Ec & T3).
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Ne].
 { left. exact (empty_form h mg n m t C H R0 R1 ltac:(lia) Ec T3 F (conj Ev Cap)). }
 assert (Odd:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (Z_le_gt_dec (15*charge P x) (352*scale P)) as [Low|High].
 2: { left. exact (lin3yb1_ladder3.high_form h mg n m t C H R0 R1 Day Odd Cap (Z.gt_lt _ _ High)). }
 assert (T13:t=1 \/ t=3) by (pose proof (Nat.div_mod_eq C 2);lia).
 destruct T13 as [One|Three].
 - left. rewrite One in Day |- *. exact (lin3xy3_mid.one_form h mg n m C H R0 R1 Day Cap Low).
 - right. split;[exact Three|]. split;[exact Low|]. rewrite Three in Day |- *. exact (call_form h mg n m C R0 R1 Day Cap Low).
Qed.

(* The same two outcomes apply to a pinch, a fold, a child and a
   line. Only the light contact on the third quiet turn calls back. *)
Theorem return_root x mg n m t C :
 let k:=level n in let P:=upperP k in
 let u:=if lin3yb1_root.first_dec LINE_ k C then C else S C in
 x<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3yc1_form.rootDay n m t C ->
 exists again,(again=true -> t=3 /\ ~lin3h68_root.rootFirstL LINE_ k C /\
   (15*charge P (@lin3yb1_mnum.lx LINE_ k C)<=352*scale P)%Z) /\
 exists j Br f,lin3ya7_roots.rootOutcome LINE_ n C x mg again u j Br f.
Proof.
 intros k P u X R0 R1 Day. unfold u. destruct (lin3yb1_root.first_dec LINE_ k C) as [Pay|Miss].
 - destruct Day as (K & Over & _ & E & T). exists false. split;[discriminate|].
   exact (lin3ya7_roots.hold_slot LINE_ n m t C x mg ltac:(lia) Over Pay E T X R0 R1).
 - destruct (root_split x mg n m t C X R0 R1 Day Miss) as [Form|(Three & Low & Form)].
   + exists false. split;[discriminate|]. exact (lin3ya7_roots.place_slot LINE_ n m t C x mg false Day Form).
   + exists true. split;[intros _;exact (conj Three (conj Miss Low))|].
     exact (lin3ya7_roots.place_slot LINE_ n m t C x mg true Day Form).
Qed.
End Miss.
End lin3ya6_miss9.

Module lin3ya6_proot.
(* The root decides whether the first row has an extra visit. Both returns use its exact reading. *)
(* Starting at C+1 saves one pass of width P+3. A direct root
   provides this width itself. A root with a single gap gets the
   missing width from an extra visit to the first row. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e671_law lin3e720_land lin3e729_slots lin3xt2_prod.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation rOK := lin3f10_guard.rOK.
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

Lemma ordinary R b : reading k 1 9 R b -> WalkG n0 R.
Proof.
 destruct R as [u m B f]. intros (H & Ok & lo & gr & U & Gr & Rd).
 refine (walk_seed n0 u m B f gr K (lin3v06_dates.root_big k K) _ H Ok Rd).
 cbn [gU] in U. lia.
Qed.

Variables (x:nat) (mg:Z).
Hypotheses (X:x<=1) (R0:rOK mg) (R1:rOK (mg+1)).

Definition rootMotion b R : Prop :=
 forall B T c,@lin3yc1_form.rowUse false k (lin3e668_law.finalCall C) b B T ->
 lin3e786_clock.arrived n C B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (rearG n0 R T) dst.
Definition rootCases : Prop := exists R b,reading k x mg R b /\
 (b=true -> gF R=FE /\ lin3xu0_state.raisedOK k 0) /\ rootMotion b R.

Theorem root_cases : rootCases.
Proof.
 pose proof (lin3v06_dates.root_big k K) as Big.
 set (m:=(C-12)/4). set (t:=(C-12) mod 4).
 assert (Ec:C=4*m+12+t /\ t<=3).
 { unfold m,t. pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (Day:@lin3yc1_form.rootDay false n m t C) by exact (conj K (conj (root_date k ltac:(lia)) (conj Big Ec))).
 destruct (@lin3ya6_miss9.return_root false x mg n m t C X R0 R1 Day)
    as (b & Extra & j & Br & f & Range & J & _ & Ready & Fr & (lo & gr & Cost & Bound & _ & Read) & Run).
 set (u:=if lin3yb1_root.first_dec false k C then C else S C) in *.
 exists (mkG u j Br f),b. split.
 { split;[exact J|]. split;[exact Ready|]. exists lo,gr. exact (conj Cost (conj Bound Read)). }
 split.
 - intro A. split;[exact (Fr A)|]. destruct (Extra A) as (Three & _ & H).
   assert (M:C mod 4=3) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));lia).
   change (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z in H.
   exact (lin3ya6_gone.raised_two k K M ltac:(lia) ltac:(lia)).
 - intros B T c Call Arr. destruct (Run _ _ _ Call Arr) as (mid & Y & w & Go & At & Old).
   destruct (lin3xt2_site.kept_site n u j (Br T) Y w mid K Range Ready At Old) as (dst & Steps & Site).
   exists dst. exact (conj (evstep_progress_trans _ _ _ _ Go Steps) Site).
Qed.
End Law.
End lin3ya6_proot.

Module lin3yb1_edge5.
(* At C = 4m+15 the root may call row two once more. The two tape
   actions M and M1 then differ by precisely this walk. *)
Import lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootX := lin3yb1_root.rootX.
Definition rowMaps n m again (M M1:list run->list run) : Prop :=
 forall X,@lin3yc1_form.rowUse true (level n) m again (M X) (M1 X).
Definition edge3 (k:nat) : Prop := rootT k=3 /\ ~lin3yb1_root.rootPays k /\ (15*lin3e772_index.chargeAt (upperP k) (rootX k)<=352*4^Z.of_nat (upperP k))%Z.
End lin3yb1_edge5.

Module lin3yb1_mroot.
(* The root pays at C or takes a final step to C+1. Only a low charge at C = 4m+15 revisits row two. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place.
Local Opaque lastTurnL upperP.
Section Miss.
Variable n:nat.
Local Notation k := (level n).
Local Notation C := (lin3yb1_own.rootC k).
Local Notation m := (lin3yb1_own.rootM k).
Local Notation t := (lin3yb1_own.rootT k).
Hypothesis K9 : 9<=k.
Definition result (again:bool) u := exists j Br f,(again=true -> f=lin3f27_link.FE) /\
 forall M M1,lin3yb1_edge5.rowMaps n m again M M1 -> lin3ya7_step.rootLawOn n C u j Br (f,3) M M1.
Theorem root_any : exists again,(again=true -> lin3yb1_edge5.edge3 k) /\ result again (lin3yb1_root.rootS k).
Proof.
 pose proof (lin3h68_root.root_dateL true k ltac:(lia)) as Over.
 assert (Day:@lin3yc1_form.rootDay true n m t C).
 { split;[lia|]. exact (conj Over (conj (lin3yb1_own.own_big n K9) (lin3yb1_own.own_date n K9))). }
 destruct (@lin3ya6_miss9.return_root true 1 9 n m t C (le_n 1)
   (proj1 lin3xv7_root.rok_nine) (proj2 lin3xv7_root.rok_nine) Day)
   as (again & Extra & j & Br & f & Out).
 exists again. split;[exact Extra|]. exists j,Br,f.
 pose proof Out as (_ & _ & _ & _ & Front & _). split;[exact Front|].
 intros M M1 Change. refine (lin3ya7_roots.line_law n C again (lin3yb1_root.rootS k) j Br f M M1 ltac:(lia) Over _ Out Change).
 pose proof (lin3yb1_own.own_early n K9). pose proof (lin3yb1_root.start_range k). lia.
Qed.
End Miss.
End lin3yb1_mroot.
