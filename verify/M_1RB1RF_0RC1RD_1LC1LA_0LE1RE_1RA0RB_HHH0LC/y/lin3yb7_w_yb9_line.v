(* lin3yb7_w_yb9_line, by hand (stage lin3yb9): THE ONE-SHORT UNPAID ROWS OF THE LINE.
   lineDeck k i d W xs u : what lin3yb7_w_yb1_kindA.rowFacts says of the deck, without 8 k + 400 <= h and with dM d <= the ceiling of the row (row_ceil: true for the decks of the line).
   nearRowGives cy : a pass (cy = false) or a pass from one visit of the row above (cy = true, the carrying row), raiseM, the walk at the plain deadline with exit nx false, at the raised one with nx true; a carrying row never leaves on FV.
   near_any  : EVERY row with S u = D and price < toll, i >= 2, has it, cy = lin3yb7_w_xz0_deep.carryV (date 0 mod 4 and 15 A <= 352 X).   near_root : the same at the line's own root, no date premise left.
   near_over_tied : a carrying one lies under a TIED row, always.   TiedReads : what that row owes, the ONE premise: raiseM and the raised walk with exit cutFront from every front but FV (F1 too).
   tied_far  : TiedReads holds when 2 (8 k + 64 + 8 (i + 1)) <= its date, i its own index (lin3yb7_w_yb1_tied).   Below that date it stays a premise.   No level, no test, no step bound. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3xz4_row lin3xz4_num lin3yb7_w_xz5_price lin3xy9_clock lin3e695_turn lin3v13_scan lin3e766_view lin3xz0_layer lin3xy4_walk lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
From L3 Require lin3xx7_slot lin3xx6_route lin3yb7_w_xz1_line lin3xz6_carry lin3yb7_w_xz6_cell lin3yb1_carry lin3yb7_w_yb1_bare lin3yb7_w_xz0_carry lin3e769_ready lin3e230_cost lin3e582_route lin3h32_line lin3x93_route lin3e768_prior lin3e583_block lin3e566_core lin3e768_pass lin3f34_rows lin3xi2_spent lin3e525_tick lin3e271_full lin3xz1_walk lin3xz1_saved lin3xz1_miss lin3xz1_far lin3xz1_plain lin3xz1_spent lin3xz1_strip lin3xz1_band lin3yb7_w_xz3_adic lin3xz3_band lin3yb7_w_xz5_adic lin3e767_fund lin3e767_walk lin3e566_stream lin3xu8_good lin3e645_wide lin3e722_gap lin3e288_reserve lin3e772_rich lin3e40_w4 lin3e771_walk lin3e664_prefix lin3e695_edge lin3e672_lean lin3e666_tail lin3e674_clock lin3e774_inside lin3e774_residue lin3e34_tr lin3e581_range lin3xe2_row lin3yb7_w_yb1_tied lin3i49_form lin3e323_base lin3e570_block lin3e647_price lin3e775_seed lin3e669_align.
From L3 Require Import lin3e716_turn lin3i38_kept lin3e716_rear lin3e318_three lin3i36_visit lin3i38_kept lin3e551_read lin3e594_prefix lin3e570_quiet.
From L3 Require Import lin3xy2_tape lin3yb7_w_xy2_rows lin3e570_row.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation front := lin3f27_link.front.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation raiseM := lin3yb7_w_yb1_tied.raiseM.
Local Notation tm := lin3r_rules.tm.
From L3 Require lin3yb7_w_xz0_top lin3yb7_w_xz0_flag lin3yb7_w_xz5_price lin3yb7_w_yb9_near lin3yb9_tie lin3yb7_w_yb1_ckind lin3w12_rowg lin3x12_guard lin3yb7_w_xz0_deep lin3xy9_far lin3xy9_top lin3xz5_up lin3yb7_w_yb1_lineT lin3xt3_lorbit lin3f59_rows lin3w11_mass lin3yb1_own lin3yb7_w_xy2_kind lin3yb1_date lin3yb1_rect.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation lCeil := lin3yb1_date.lCeil.
Local Notation sl := lin3yb1_date.sl.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation carryV := lin3yb7_w_xz0_deep.carryV.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation nearRowGives := lin3yb7_w_yb9_near.nearRowGives.
Local Notation markR := lin3yb7_w_yb1_kindA.markR.
Definition lineDeck (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (u:nat) : Prop :=
 (dlam d=lamT (S i) /\ dkap d=kapT k (S i) /\ dP d=PL k (S (S i))) /\ lin3x17_row.rowRect d W xs (8+4*thirdLength u+sl u) ((8+4*thirdLength u+sl u)/2) /\
 (lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ lin3e579_class.compatible d) /\ dh d<=4*k+20 /\ (lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) (xs 0)=W /\ (16336*W=lin3w11_mass.massR k i)%Z) /\
 (dh d=dh (rD k i) /\ dc d=dc (rD k i)) /\ (dM d<=lCeil k i)%Z.
(* the money of the line's decks *)
Lemma row_ceil n j : (dM (lin3i31_tower.dscG (level n) j)<=lCeil (level n) (S j))%Z.
Proof.
 destruct j as [|j].
 - apply Z.le_refl.
 - rewrite (lin3xt3_lorbit.row_profile (level n) j). apply Z.le_refl.
Qed.
Theorem carry_true k m i : 9<=lU k m i -> carryV k m i=true -> lU k m i mod 4=0 /\ (15*chargeAt (lSz k i) (lP k i (lU k m i))<=352*4^Z.of_nat (lSz k i))%Z.
Proof.
 intros U9 H. destruct (andb_prop _ _ H) as (A & B). apply Z.leb_le in B. split;[|exact B].
 pose proof (proj2 (proj2 (lin3yb7_w_xz0_top.carryL_row k m i A))) as Sl. exact (lin3yb7_w_yb1_lineT.slot_four _ U9 Sl).
Qed.
Theorem carry_flag k m i : 9<=lU k m i -> S (lU k m i)=lM k m i -> 7<=k -> (lP k i (lU k m i)<tollL (lSz k i))%Z -> lU k m i mod 4=0 -> (15*chargeAt (lSz k i) (lP k i (lU k m i))<=352*4^Z.of_nat (lSz k i))%Z -> carryV k m i=true.
Proof.
 intros U9 Eu K Lo M4 Ch. unfold lin3yb7_w_xz0_deep.carryV,lin3yb7_w_xy2_kind.carryL,lin3yb7_w_xy2_kind.missN,lin3yb7_w_yb1_ckind.carryN,lin3yb7_w_yb1_ckind.tieN,lin3yb7_w_yb1_ckind.paidN.
 rewrite (proj2 (Nat.eqb_neq _ _) (ltac:(lia):lU k m i<>lM k m i)),(proj2 (Z.leb_gt _ _) Lo),(proj2 (Z.leb_le _ _) Ch).
 assert (Sl:sl (lU k m i)=3) by (unfold lin3yb1_date.sl;pose proof (Nat.div_mod_eq (lU k m i) 4);pose proof (Nat.div_mod_eq (lU k m i-9) 4);pose proof (Nat.mod_upper_bound (lU k m i-9) 4 ltac:(lia));lia).
 rewrite Sl. assert (Cp:(lP k i (lU k m i)<=AP (lSz k i))%Z).
 { pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as A. pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i K)) as B. unfold lin3yb1_date.lSz in *. unfold lin3e772_index.chargeAt in Ch. clear - A B Ch. lia. }
 rewrite (proj2 (Z.ltb_ge _ _) Cp). reflexivity.
Qed.
(* the date of the fee of a cell, u - 3 *)
Lemma fee_date k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> (Z.of_nat k+Z.of_nat i+6<=2^Z.of_nat (S i)*Z.of_nat (S (lU k m i-3)-S (lU k m i-3)/2))%Z.
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as F. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as Fo. set (u:=lU k m i) in *.
 assert (D1:22*4^(k-5-i)<=S (u-3)-S (u-3)/2) by (pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));pose proof (Nat.div_mod_eq (S (u-3)) 2);lia).
 set (a:=k-5-i) in *. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (proj1 (Nat2Z.inj_le _ _) D1)]].
 assert (E1:(Z.of_nat i+1<=2^Z.of_nat i)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat i) ltac:(lia) ltac:(lia));lia).
 assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+i) by lia.
 rewrite Nat2Z.inj_mul,Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (E4:(2^Z.of_nat i*1<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
(* the price of the deck is the price of the line *)
Lemma deck_price k i d W xs u : lineDeck k i d W xs u -> rowPrice d (xs 0) u=lP k i u.
Proof.
 intros ((El & Ek & _) & R & _ & _ & (Bw & Ma) & _). change (valueAt d (xs 0) u (u/2)=lP k i u). exact (lin3yb1_rect.value_is k i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)).
Qed.
(* EVERY ONE-SHORT UNPAID ROW *)
Theorem near_any n m i d W xs : let k:=level n in let u:=lU k m i in 9<=k -> 2<=i -> i+5<=k -> 49<=lU k m (k-5) -> S u=lM k m i -> (lP k i u<tollL (lSz k i))%Z -> lineDeck k i d W xs u ->
 exists v S0 nx,nearRowGives (carryV k m i) d (xs 0) (thirdLength u) u v S0 nx.
Proof.
 intros k u K I2 I T Eu Lo D. pose proof (deck_price k i d W xs u D) as Pr. pose proof D as ((El & Ek & Ep) & R & (Ra & Li & Co) & Dh & _ & (Fh & Fc) & Mo).
 assert (Sz:dP d=lSz k i) by exact Ep.
 pose proof (lin3yb1_date.low_top k m T i I) as F. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as Fo. assert (U13:13<=u) by (unfold u;pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));lia).
 destruct (lin3yb1_date.split_date u ltac:(lia)) as (Es & Q). change (lin3yb1_date.sl u) with (sl u) in Es,Q.
 pose proof (lin3xy9_clock.line_ready k m i ltac:(lia) I T:lin3xy9_clock.readyAt k (S i) u) as Rdy. pose proof (lin3yb7_w_xz5_price.date_far k m i ltac:(lia) I T:lin3yb7_w_xz5_price.farAt k i u) as Far. pose proof (fee_date k m i ltac:(lia) I T) as Fee. fold u in Fee.
 assert (Mny0:(dM d<rowPrice d (xs 0%nat) u)%Z).
 { rewrite Pr. destruct (proj1 (proj2 (lin3yb1_date.date_line k m i))) as [E|E];[fold u in E;exfalso;lia|]. fold u in E. exact (Z.le_lt_trans _ _ _ Mo E). }
 assert (Flag:carryV k m i=true <-> u mod 4=0 /\ (15*chargeAt (dP d) (rowPrice d (xs 0%nat) u)<=352*4^Z.of_nat (dP d))%Z).
 { rewrite Pr,Sz. split;[intro H;exact (carry_true k m i ltac:(fold u;lia) H)|]. intros (M4 & Ch). apply (carry_flag k m i);fold u;[lia|lia|lia|exact Lo|exact M4|exact Ch]. }
 set (r0:=xs 0) in *. set (h:=thirdLength u) in *. set (q:=sl u) in *. rewrite <-Pr,<-Sz in Lo. clearbody h q u. subst u.
 destruct (Z_le_gt_dec (rowPrice d r0 (thirdDate h+q)) (AP (dP d))) as [Cap|Mi].
 - exact (lin3yb7_w_yb9_near.low_kind n i d W xs h q (conj K (le_n _)) I El Ek Ep R Ra Li Co Dh Fh Fc Q Rdy Far U13 Mny0 I2 Cap _ Flag (fun _=>Fee)).
 - assert (Nf:carryV k m i=false).
   { destruct (carryV k m i) eqn:C;[|reflexivity]. exfalso. destruct (proj1 Flag eq_refl) as (_ & Ch). pose proof (lin3yb7_w_xy2_lean.sizes d W xs h q R) as (A & B & _). unfold lin3e772_index.chargeAt in Ch. clear - Ch Mi A B. pose proof (Zle_0_nat (dP d)) as N0. revert Ch Mi A B N0. generalize (rowPrice d r0 (thirdDate h+q)) (AP (dP d)) (4^Z.of_nat (dP d))%Z (Z.of_nat (dP d)). clear. intros a b c e Ch Mi A B N0. lia. }
   exact (lin3yb7_w_yb9_near.law_row d xs h q _ Nf (lin3yb7_w_yb9_near.near_missed n i d W xs h q (conj K (le_n _)) I El Ek Ep R Ra Li Co Dh Fh Fc Q Rdy Far U13 Mny0 ltac:(clear - Mi;exact (Z.gt_lt _ _ Mi)) Lo)).
Qed.
(* AT THE LINE'S OWN ROOT: no premise on a date *)
Theorem near_root n i d W xs : let k:=level n in let m:=rootM k in let u:=lU k m i in 9<=k -> i+5<=k -> S u=lM k m i -> (lP k i u<tollL (lSz k i))%Z -> lineDeck k i d W xs u ->
 exists v S0 nx,nearRowGives (carryV k m i) d (xs 0) (thirdLength u) u v S0 nx.
Proof.
 intros k m u K I Eu Lo D. destruct (lin3xy9_far.near_rows k i K I Eu Lo) as (I3 & _).
 exact (near_any n m i d W xs K ltac:(lia) I (lin3xz5_up.date49 k (k-5) K ltac:(lia)) Eu Lo D).
Qed.
(* THE ROW ABOVE A CARRYING ONE: ALWAYS TIED, AND IT PAYS *)
Theorem near_over_tied k i : 9<=k -> i+5<=k -> S (lU k (rootM k) i)=lM k (rootM k) i -> (lP k i (lU k (rootM k) i)<tollL (lSz k i))%Z -> carryV k (rootM k) i=true ->
 lU k (rootM k) (S i)=lM k (rootM k) (S i) /\ (tollL (lSz k (S i))<=lP k (S i) (lU k (rootM k) (S i)))%Z.
Proof.
 intros K I Eu Lo C. pose proof (lin3xz5_up.date49 k i K I) as U. destruct (carry_true k _ i (Nat.le_trans 9 49 _ ltac:(lia) U) C) as (M4 & _).
 destruct (lin3xy9_far.near_split k i K I ltac:(lia) Lo) as [(_ & E)|N];[exfalso;lia|].
 pose proof (lin3yb9_tie.near_tied k i K I N M4) as T. split;[exact T|]. exact (lin3xz5_up.tie_paysR k i K I M4 ltac:(lia) T).
Qed.
(* THE ONE PREMISE: what the tied row owes.  Its exit does not depend on the entry front. *)
Definition tiedAt (d:ldat) (r:Z) (u:nat) : Prop := let v:=lin3i38_kept.cutFields d r (thirdLength u) (sl u) in raiseM d r u u v None /\
 ((valueAt d r u 0<=AP (dP d))%Z \/ spentMark d r u -> Pnx (dP d)+39+rowGrow d r u (S u)+4<=lin3e714_train.limit (dP d) -> linkM true d r u u (S u) v None (fun _=>lin3x12_guard.cutFront (sl u))).
Definition TiedReads (k m i:nat) : Prop := forall d W xs,lineDeck k i d W xs (lU k m i) -> tiedAt d (xs 0) (lU k m i).
Theorem tied_far k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> (tollL (lSz k i)<=lP k i (lU k m i))%Z -> 2*(8*k+64+8*S i)<=lU k m i -> TiedReads k m i.
Proof.
 intros K I T Tl Bg d W xs D. set (u:=lU k m i) in *. pose proof (deck_price k i d W xs u D) as Pr. pose proof D as ((El & Ek & Ep) & R & (Ra & Li & Co) & Dh & _).
 destruct (lin3yb1_date.split_date u ltac:(lia)) as (Es & Q). pose proof (lin3xy9_clock.ready_age k (S i) u _ Dh (lin3xy9_clock.line_ready k m i K I T)) as Ag.
 assert (Tl':(tollL (dP d)<=rowPrice d (xs 0%nat) u)%Z) by (rewrite Pr,Ep;exact Tl). unfold tiedAt. cbv zeta. set (h:=thirdLength u) in *. set (q:=sl u) in *. clearbody h q u. subst u. split.
 - exact (lin3yb7_w_yb1_tied.tied_raise k (S i) d W xs h q K ltac:(lia) El Ep R Ra Li Co Q Ag Tl').
 - exact (lin3yb7_w_yb1_tied.tied_link k (S i) d W xs h q K ltac:(lia) El Ek Ep R Ra Li Co Q Ag (lin3yb7_ready.date_old _ _ _ Bg) Tl' _).
Qed.
(* the exit of the premise is the exit frontOf of the tied row in pinch and fold *)
Lemma exit_same s : lin3x12_guard.cutFront s=lin3w12_rowg.frontOf s. Proof. destruct s as [|[|s]];reflexivity. Qed.
(* the facts lin3yb1 hands to a law give the deck; the two numbers 9 <= u and 8 k + 400 <= h in them are not used *)
Lemma facts_deck n m i d W xs pm : lin3yb7_w_yb1_kindA.rowFacts n m i d W xs pm -> (dM d<=lCeil (level n) i)%Z -> lineDeck (level n) i d W xs (lU (level n) m i).
Proof.
 unfold lin3yb7_w_yb1_kindA.rowFacts,lineDeck. cbv zeta. intros (_ & A & B & C & (D & _) & E & _ & _ & _ & _ & _ & F & _) G. repeat (split;[assumption|]). exact G.
Qed.
