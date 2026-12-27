(* 9 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e110_to_h08_path
 e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e307_to_xi2_seed e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e491_to_e706_join e499_to_e512_hit e51_to_e111_item
 e547_to_h17_limit e649_to_ya6_rows e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e713_to_e722_cap
 e714_to_x04_gap e724_to_f80_f23_bottom e732_to_v12_mid e734_to_x03_tape e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall
 e74_to_e196_spill e764_to_xy4_read e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall e77_to_perf_ta e83_to_e89_tokj e84_to_e714_step e93_to_e612_life
 ex4_to_xv5_root ex6u_to_xw8_marg ex7_to_xu3_back exd_to_xx0_root exi_to_exk_root exk_to_xt9_core exk_to_ya6_k3 exv_to_xy0_read f14_to_v16_word
 f17_to_h93_rows i03_to_v13_slot i03_to_zf0_contact i04_to_x47_face i24_to_x05_three m1_to_m2_reent r13_to_r13_tlaw v07_to_xb8_zeron
 v08_to_xs8_ladmarg v18_to_w43_level w22_to_xh1_guard w41_to_xt7_root w58_to_xs8_ladfold x11_to_xt2_root x11_to_xv9_layers x11_to_xx1_num
 x48_to_xw8b_two xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xv5_to_ya6_two xv7_to_ya4_miss1 xv9_to_xw4b_read xv9_to_xx3_high xw2_to_xw2_room
 ya6_one_to_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.

Module lin3xv7_slot.
(* The slot behind a root at C = 3 mod 4, for every contact below the ladder (15 A <= 352 X, about x <= 88/15 X).
   The slot holds one gap, the token of the root's contact. It falls linearly to 0 exactly at 15 A = 352 X, where the ladder starts (edge_poly: 22 f - 30
   r >= 11520 X P there). The pass that reads it needs the gap only to pay the register's size (lin3e714_step.bank_marker), and X <= gap is enough for
   that (edge_token).
   three_walk: the walk of the root part at C = 3 over the slot, one visit or two, for 15 A <= 352 X. *)
Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro
 lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist
 lin3e669_origin lin3e715_saved lin3e221_loop lin3e671_law lin3e259_index lin3e548_cut lin3e720_land lin3e724_origin lin3e668_law lin3e505_pay
 lin3e557_fields lin3e714_train lin3e27_geo lin3e257_gate lin3i09_slots lin3e549_second lin3e549_bounds lin3e507_seq lin3e551_gap lin3e38_k2.
Local Open Scope Z_scope.
Local Opaque p4 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma edge_inputs A p L O E b c x G :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 -> 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=c -> 4*c<=A -> 0<=x -> 15*(12*p+16+4*x)<=352*A ->
 G=(128*A+1)*b+O-4+4*c-(24*L-9*p-4)-(8*L-3*p-4) ->
 let w:=A*A in let r:=128*A*x+E-(G-4) in
 -64*w<=r /\ 11520*(A*p)<=22528*w-30*r /\ 0<=(128*A+1)*x+O-3-(128*A*x+E)+(G-4)<=2048*w /\ 1000*(2*p+3+3)<=w.
Proof.
 intros A0 U V L0 B D X Y J K T H Eq w r.
 assert (AA:1000000*A<=A*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) X) as B0. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Y) as B1.
 pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) T) as X0. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H) as X1.
 replace (A*(15*(12*p+16+4*x))) with (180*(A*p)+240*A+60*(A*x)) in X1 by ring. replace (A*(352*A)) with (352*(A*A)) in X1 by ring.
 replace (A*(4*b)) with (4*(A*b)) in B1 by ring.
 unfold r,w. replace (128*A*x) with (128*(A*x)) by ring. replace ((128*A+1)*b) with (128*(A*b)+b) in Eq by ring. replace ((128*A+1)*x) with (128*(A*x)+x) by ring.
 repeat split;lia.
Qed.
Lemma edge_poly A f p q r d y G : 1000000<=A -> let w:=A*A in f=1024*w -> 1<=q -> p=2*q+3 -> 1000*(p+3)<=w -> -64*w<=r -> 11520*(A*q)<=22528*w-30*r -> 0<=d<=2048*w -> 16*y=f*f ->
 15*(G-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*r+15*d+5*(2*f+12*p+55) -> A<=G<=64*y.
Proof.
 intros A0 w F Q0 Ep P R0 R1 D Y H. subst f. assert (AA:1000000*A<=w) by (unfold w;apply Z.mul_le_mono_nonneg_r;lia).
 assert (E:22*(1024*w)^2-30*(1024*w)*r=1024*(w*(22528*w-30*r))) by ring.
 assert (Lo:w*(11520*(A*q))<=w*(22528*w-30*r)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Up:w*(22528*w-30*r)<=w*(24448*w)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (P1:120*(p+3)*(1024*w+1)<=1024*(w*(11000*(A*q)))).
 { assert (S1:p+3<=8*q) by lia. assert (S2:(p+3)*(1024*w+1)<=8*q*(1025*w)) by (apply Z.mul_le_mono_nonneg;lia).
   assert (S3:0<=w*q) by (apply Z.mul_nonneg_nonneg;lia). assert (S4:1000000*(w*q)<=A*(w*q)) by (apply Z.mul_le_mono_nonneg_r;lia).
   replace (w*(11000*(A*q))) with (11000*(A*(w*q))) by ring. replace (8*q*(1025*w)) with (8200*(w*q)) in S2 by ring. lia. }
 assert (P2:0<=120*(p+3)*(1024*w+1)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Aq:A<=A*q) by (rewrite <-(Z.mul_1_r A) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (P3:A<=w*(A*q)) by (replace A with (1*A) at 1 by ring;apply Z.mul_le_mono_nonneg;lia).
 replace (w*(11520*(A*q))) with (11520*(w*(A*q))) in Lo by ring. replace (w*(11000*(A*q))) with (11000*(w*(A*q))) in P1 by ring. replace (w*(24448*w)) with (24448*(w*w)) in Up by ring.
 replace ((1024*w)*(1024*w)) with (1048576*(w*w)) in Y by ring. assert (W2:1000*w<=w*w) by (apply Z.mul_le_mono_nonneg_r;(clear - A0 AA Q0 w;lia)).
 split;lia.
Qed.
Theorem edge_token P b c x : RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c -> 0<=x -> x mod 4=3 -> 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 let v:=token P x (train_cost P b c)-2 in p4 P<=v<=64*p4 (Pnx P) /\ v mod 4=3.
Proof.
 intros R M B C X0 S0 W v. set (g:=train_cost P b c) in *.
 destruct (gold _ _ _ R M B C) as [Eq Digit]. fold g in Eq,Digit.
 pose proof (proj1 R) as L. pose proof (A_big P L) as A.
 destruct B as (B & U & _). destruct C as (C & V & _).
 unfold hitCost,tollL in Eq. rewrite (KR_R _ L) in Eq at 2. rewrite (UK_R _ L) in Eq.
 destruct (edge_inputs _ _ _ _ _ _ _ _ _ A (Nat2Z.is_nonneg P) (n_A _ L) (L_A _ L) (og_full P R) (OGPE_R _ L) B U C V X0 W Eq) as (Low & High & Size & Sm).
 assert (E:15*(v-4)=yield3 P x g).
 { unfold v. replace (token P x g-2-4) with (token P x g-6) by lia. exact (proj1 (exact_fees P x g)). }
 unfold yield3,price3,CD in E. fold (pc3 P) in E.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in E by (unfold pc3;(clear;lia)).
 split.
 - rewrite (p4_eq P). exact (edge_poly (4^Z.of_nat P) _ (2*Z.of_nat P+3) (Z.of_nat P) _ _ _ _ A (third_ff P) ltac:(pose proof (proj1 L);lia) eq_refl Sm Low High Size (next_y P) E).
 - assert (F:FF (pc3 P) mod 4=0) by (rewrite third_ff;lia).
   assert (D:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;(clear - A;lia)).
   exact (token_res _ _ _ _ _ _ _ _ F S0 (og_digit P R M) D Digit E).
Qed.
(* the slot itself: one gap G, X <= G <= 64 * 4^(Pnx P), G = 3 mod 4 *)
Import lin3r_rules lin3b2_rle lin3e17_val lin3e107_cfold lin3e111_marg lin3i03_meter lin3e714_reserve lin3e735_full.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque BQ.
Theorem slot_edge k : 6<=k -> rootDate k mod 4=3 -> (0<=contact k)%Z -> (contact k mod 4=3)%Z -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z ->
 exists m G,lin3e720_land.slots k (S (rootDate k))=(m,G,None,None) /\ rN G=3 /\ (p4 (upperP k)<=Z.of_N G<=64*p4 (Pnx (upperP k)))%Z.
Proof.
 intros K M X0 X3 W. set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F. pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 pose proof (lin3x05_carry.slots_next k C L12 M) as Sl. cbv zeta in Sl. set (u:=S (finalCall C)) in *. set (e:=rootAge u).
 pose proof (lin3x05_carry.call_date C L12 M) as CD. fold u in CD.
 assert (EC:C=2*e+3) by (rewrite CD;unfold callDate,e,rootAge;lia).
 assert (Mk:S (S e)=mk2 C) by (rewrite EC;unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);(clear - e;lia)).
 pose proof (lin3x05_carry.over_token k u ltac:(lia)) as T. cbv zeta in T. fold e in T. rewrite <-CD,Mk in T.
 assert (Xe:exitPay k C (mk2 C)=contact k) by (unfold lin3x05_guard.contact,lin3h15_e505_pay.exitPay;rewrite <-(bottom_cash k C ltac:(clear - K;lia));reflexivity).
 rewrite Xe in T.
 assert (Eb:earlyPrice (upperP k) (exitPay k (2*e+1) (S e))).
 { replace (S e) with (mk2 (2*e+1)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 0);lia). exact (earlier k C (2*e+1) K F ltac:(unfold e,rootAge;(clear - C u;lia)) ltac:(clear - C EC e;lia)). }
 assert (Ec:earlyPrice (upperP k) (exitPay k (2*e+2) (S e))).
 { replace (S e) with (mk2 (2*e+2)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 1);lia). exact (earlier k C (2*e+2) K F ltac:(unfold e,rootAge;lia) ltac:(lia)). }
 assert (P4:upperP k mod 4=0) by (apply Nat.Lcm0.mod_divide;exists (lin3e35_kap.PK k+2);unfold upperP,Pnx;lia).
 destruct (edge_token (upperP k) _ _ (contact k) (regA_PL k 1 ltac:(lia)) P4 Eb Ec X0 X3 W) as (Bd & V3).
 change (train_cost (upperP k) (exitPay k (2*e+1) (S e)) (exitPay k (2*e+2) (S e))) with (fee k e) in Bd,V3.
 replace (token (upperP k) (contact k) (fee k e)-2)%Z with (normalGap k (S u)) in Bd,V3 by lia.
 pose proof (lin3f27_link.p4_nonneg (upperP k)) as N0.
 do 2 eexists. split;[exact Sl|]. split;[|rewrite Z2N.id by lia;exact Bd].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by lia. exact V3.
Qed.
(* one gap read by the pass *)
Lemma read_gap P G y s : 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (lin3f27_link.FE,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros L G3 Gb Y Lim H. set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S y) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 assert (Mk:exists a,lin3e93_sweep.vmk s G=Some a /\ lin3e714_reserve.margin (9+1) (p4 Q) lin3e93_sweep.KE 1 (S y) (rN G) a).
 { destruct H as [H|H].
   - pose proof (lin3f23_read.lift_any 9 (p4 P) Q lin3e93_sweep.KE 1 y 3 s ltac:(unfold lin3f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3e714_step.bank_marker (9+1) (p4 Q) lin3e93_sweep.KE 1 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)).
   - pose proof (lin3f23_read.lift_any 9 (p4 P) Q lin3e93_sweep.KV 1 (S y) 3 s ltac:(unfold lin3f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3v13_slot.rejoin_any (9+1) (p4 Q) 1 (S y) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E & V). rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 1 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
Local Notation occE n0 := (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Theorem three_walk n0 z mm : let k:=level (S n0) in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> (contact k<=AP (upperP k))%Z ->
 (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z -> lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (occE n0).
Proof.
 intros k Kz P64 BC M Cap W V. assert (K:6<=k) by lia.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0). pose proof (proj1 Rg) as Big.
 destruct (slot_edge k K M X0 X3 W) as (m & G & Sl & G3 & Gb).
 unfold lin3xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF]. fold k. rewrite (lin3x05_slot.mark_odd _ Odd).
 apply (lin3xv7_root.walk_bottom n0 z mm _ lin3f27_link.FE 1 Kz P64 BC Odd Cap ltac:(lia));[|exact V].
 intros y s Y Lim Fr. destruct (read_gap (upperP k) G y s ltac:(lia) G3 Gb Y Lim Fr) as (o & l & e & R1 & M1 & D1).
 exists o,l,e. split;[exact R1|]. split;[exact M1|]. intro X. unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv]. fold k. rewrite Sl. exact (D1 X).
Qed.
End lin3xv7_slot.

Module lin3xv7_cover.
(* Occupied roots and the ladder: at an odd root date with x <= AP and 352 X < 15 A the price lies on rung 0 or 1 (rung_of). *)
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e671_law.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Section Gaps4.
Variable k : nat.
(* Two cases of an occupied root at C = 3 mod 4. The first strip lies below the ladder, with the contact above 23/4 X. The second is rung 0 where the
   rest of the fee, 1 mod 4, is too small for the word WOv(2P+2). lin3ya6_level6.root_classes11 covers both. *)
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Definition GAP_occ_three4 : Prop := rootDate k mod 4=3 /\ ((23*X<4*contact k /\ 15*A<=352*X) \/ (3999*X<150*A /\ 15*A<=472*X))%Z.
End Gaps4.
Lemma odd_one m : m mod 4=1 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma odd_three m : m mod 4=3 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma small_level P : 976<=P -> (1000*(12*Z.of_nat P+16)<=4^Z.of_nat P)%Z.
Proof.
 induction 1 as [|m H IH]. - apply Z.leb_le. vm_compute. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Section Cover4.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis (Kz:k=z+7).
(* The register is far larger than the level: every rung up to 2 is in range. *)
Lemma rung_room j : j<=2 -> k+5+j<P /\ j<=P/2.
Proof.
 intro J. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with P in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with P in S0.
 split;[lia|]. apply Nat.div_le_lower_bound;lia.
Qed.
(* which rung: x <= AP lies on rung 0 or rung 1 *)
Lemma rung_of : C mod 2=1 -> (contact k<=AP P)%Z -> (352*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z ->
 (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z /\ lin3xu2_core.onStrip P 0 (contact k) \/
 (472*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z /\ lin3xu2_core.onStrip P 1 (contact k).
Proof.
 intros Od Cap Lo. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. destruct (lin3xv7_root.root_nums k K Od) as (Rg & _). pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA.
 pose proof (lin3e774_residue.scaleS P) as S1. pose proof (proj1 Rg) as B. assert (Sp:lin3e774_residue.scale (S (P-1))=lin3e774_residue.scale P) by (f_equal;lia).
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt. cbn [lin3xu2_seed.raise].
 change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *. rewrite ?Sp,?S1. set (X:=lin3e774_residue.scale P) in *.
 destruct (Z_le_gt_dec (15*(12*Z.of_nat P+16+4*contact k)) (472*X)) as [H|H];[left|right];(split;[lia|]);split;lia.
Qed.
End Cover4.
End lin3xv7_cover.

Module lin3xv9_cover.
(* Two number facts for a root above the ladder: every price between two edges lies on a strip (strip_find), and half the size of the register leaves
   enough room (half_room). *)
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e671_law.
Local Notation scale := lin3e774_residue.scale.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Section Gaps5.

End Gaps5.
(* every price between two edges lies on a strip *)
Lemma strip_find P x : forall m,(15*(lin3e775_seed.lowStart P x)+15*lin3xu2_seed.raise P 1<8*scale P)%Z -> (8*scale P<=15*(lin3e775_seed.lowStart P x+lin3xu2_seed.raise P (S (S m))))%Z ->
 exists i,i<=m /\ lin3xu2_core.onStrip P (S i) x.
Proof.
 induction m as [|m IH];intros Lo Hi.
 - exists 0. split;[lia|]. unfold lin3xu2_core.onStrip. split;[lia|exact Hi].
 - destruct (Z_lt_le_dec (15*(lin3e775_seed.lowStart P x+lin3xu2_seed.raise P (S (S m)))) (8*scale P)) as [H|H].
   + exists (S m). split;[lia|]. exact (conj H Hi).
   + destruct (IH Lo H) as (i & I & On). exists i. split;[lia|exact On].
Qed.
Section Cover5.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation P := (upperP k).
Hypothesis (Kz:k=z+7).
Lemma half_room : k+5+P/2<P /\ 976<=P.
Proof.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with P in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with P in S0. pose proof (Nat.div_mod_eq P 2). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)). lia.
Qed.
End Cover5.
End lin3xv9_cover.

Module lin3xw8_read.
(* A bound on the refrozen word of a rung w >= P/2 of the KE ladder, for a rest that does not hold the child word: 6 LpN w is at least 4^(P/2). *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle
 lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw
 lin3e735_band lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep lin3xu3_core lin3xv7_read lin3xw2_fold lin3xw8_fold
 lin3xw8_marg.
Local Opaque p4 BQ.
Lemma six_half P w : 512<=P -> P/2<=w -> (p4 (P/2)<=Z.of_N (6*LpN w))%Z.
Proof.
 intros L W. pose proof (lin3e35_hcr.pow4_L w) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (lin3x11_debris.p4_mono (P/2) w W) as M2. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (big_price w ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)). lia.
Qed.
End lin3xw8_read.

Module lin3xw8_root.
(* restAt k : the rest g1 of the root's fee after the rung-0 cascade at C = 3 mod 4, that is, the gap behind the child word on the tape casB k 0. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Definition restAt k : N := let P:=upperP k in
 match slots k (rootDate k) with (_,_,Some g,_) => let '(_,(q,n,T,_)):=cascade P 0 (contact k) in Z.to_N (Z.of_N g-4-shortCost q n T) | _ => 0%N end.
Section Ok.

End Ok.
End lin3xw8_root.

Module lin3xw8_cover.
(* The occupied root at C = 3 mod 4 on rung 0 of the ladder. rest_facts: the rest g1 of the fee has g1 - need = 1 mod 4 (when g1 > 0) and g1 <= 64 4^(Pnx
   P), where need = 8 LpN (2P+2) - 6P - 4. GAP_occ_three6 names the contacts between 23/4 X and 352/15 X in the charge; lin3ya6_level6.occ_three_again
   covers them. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation p4 := lin3e93_sweep.p4.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Theorem rest_facts k : let P:=upperP k in 6<=k -> rootDate k mod 4=3 -> k+5<P -> (contact k<=AP P)%Z -> onStrip P 0 (contact k) ->
 (512<=P)%nat /\ lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z /\
 ((0<Z.of_N (lin3xw8_root.restAt k))%Z -> ((Z.of_N (lin3xw8_root.restAt k)-lin3xw8_pick.needR P) mod 4=1)%Z) /\ (Z.of_N (lin3xw8_root.restAt k)<=64*p4 (Pnx P))%Z.
Proof.
 intros P K M J Cap On.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 fold P in S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3e724_tok.gold P _ _ RA M4 Yb Zb) as (_ & F1).
 pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu.
 change (lin3e271_full.train_cost P _ _) with g in F1.
 pose proof (lin3xv7_root.rung_facts k 0 K Odd ltac:(fold P;lia) ltac:(lia) Cap On) as Fa. fold P in Fa.
 pose proof (proj1 Rg) as B. pose proof (lin3xu3_num.need_form P Rg Ch) as Nd.
 pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2)))%Z with (scale (S (2*P+2))) in E.
 assert (Sc:(scale (S (2*P+2))=64*(scale P*scale P))%Z) by (unfold scale;replace (Z.of_nat (S (2*P+2))) with (3+Z.of_nat P+Z.of_nat P)%Z by (clear - P;lia);rewrite !Z.pow_add_r by (clear - B P;lia);change (4^3)%Z with 64%Z;ring).
 assert (Ne:lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z) by (unfold lin3xw8_pick.needR;(clear - E Nd P Sc;lia)).
 split;[lia|]. split;[exact Ne|].
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 unfold lin3xw8_root.restAt. fold P. rewrite S3. destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _ & _ & _ & Cb & C4 & _).
 replace q with (P+(P-n)) by (clear - B P Q;lia). set (cost:=shortCost (P+(P-n)) n T) in *.
 assert (Gu:(Z.of_N g<=64*p4 (Pnx P))%Z) by (pose proof (lin3f27_link.p4_nonneg (Pnx P));(clear - B F1 Fu H P g;lia)).
 split.
 - intro Pos. rewrite Z2N.id in * by lia. destruct Md as (zz & Md). clear - F1 C4 Ne Md. clear - C4 F1 Md Ne P cost g;lia.
 - destruct (Z_le_gt_dec 0 (Z.of_N g-4-cost)) as [H|H];[rewrite Z2N.id by exact H;(clear - B C4 Cb F1 Gu P cost g;lia)|pose proof (lin3f27_link.p4_nonneg (Pnx P));(clear - B F1 Gu H P cost g;lia)].
Qed.
Section Gaps6.
Variable k : nat.
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Definition GAP_occ_three6 : Prop := rootDate k mod 4=3 /\ (23*X<4*contact k /\ 15*A<=352*X)%Z.
End Gaps6.
End lin3xw8_cover.

Module lin3xx6_cover.
(* The occupied root at C = 3 mod 4 with 15 A <= 352 X as a root part, over any rows that take one more visit. The walk is lin3xv7_slot.three_walk, the
   law lin3ya6_three.three_edge_law, where the child of the visit is ready for every hit value y with 15y+16 <= 44*4^(2P+4) (lin3e28_cert.tail_sharp). *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e671_law.
Local Notation contact := lin3x05_guard.contact.
Local Opaque lin3e573_order.valueAt rootDate upperP.
Section Cover11.
Variable (n0:nat).
(* The root part alone, over any rows that take one more visit. *)
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation occE := (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Theorem occ_threeE_B : 6<=k -> C mod 4=3 -> (15*(12*Z.of_nat P+16+4*contact k)<=352*4^Z.of_nat P)%Z -> lin3ya6_parts.RootLawAgain n0 occE.
Proof. intros K M X. exact (lin3ya6_parts.occ_edge_B n0 K M (lin3ya6_k3.three_price k K M X) X). Qed.
End Cover11.
End lin3xx6_cover.

Module lin3ya6_proot.
(* The two classes of roots of a pinch or fold level.
   rootDirect : at every stop, a root part with RootLawB (any bottom) and its walk. rootAgain : the occupied root at C = 3 mod 4, which walks through row
   two once more (RootLawAgain, front FE).
   The direct roots proved here: First, Extra (full), Void (empty), the missing root at an even date, and the occupied root at C = 1 mod 4 with contact
   <= 6 X. *)
Import List lin3r_rules lin3e221_loop lin3e41_tow lin3e671_law lin3e699_guard lin3e223_place lin3e257_measured lin3y03_num lin3w48_fast.
Local Notation contact := lin3x05_guard.contact.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation WalkG := lin3xt2_prod.WalkG.
Local Notation ofOld := lin3xt2_prod.ofOld.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Local Notation RootLawAgain := lin3ya6_parts.RootLawAgain.
Local Notation FE := lin3f27_link.FE.
Local Opaque rootDate lin3e699_guard.lastTurn upperP.
Definition rootDirect (n0 z:nat) : Prop := forall mm,StopOK (S n0) z mm -> exists R,WalkG n0 mm R /\ RootLawB n0 R.
Definition rootAgain (n0 z:nat) : Prop := forall mm,StopOK (S n0) z mm -> exists R,lin3xt2_prod.gF R=FE /\ WalkG n0 mm R /\ RootLawAgain n0 R.
(* The missing root at an even date. *)

Section Law.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma q7 : 6<=k. Proof. clear - Kz. lia. Qed.
Lemma qB : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
Lemma vis mm : StopOK n z mm -> lin3xs4_parts.Vis n0 mm.
Proof. intros (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)]. Qed.
Lemma law_new R : lin3xs4_roots.RootLawB n0 R -> RootLawB n0 (ofOld n0 R).
Proof. intros L B c At. exact (L B c At). Qed.
Lemma from_old R : (forall mm,lin3xs4_parts.Vis n0 mm -> lin3xs4_product.RootOK n0 mm R) -> lin3xs4_roots.RootLawB n0 R -> rootDirect n0 z.
Proof. intros Ro L mm St. exists (ofOld n0 R). split;[exact (lin3xv2_cover.old_walk n0 z Kz mm R St (Ro mm (vis mm St)))|exact (law_new R L)]. Qed.
Theorem first_direct : lin3e695_law.rootFirst k C -> rootDirect n0 z.
Proof.
 intro F. destruct (lin3w18_pinch.root_front k C q7 (root_date k q7) ltac:(pose proof qB;lia)) as (f & Fr).
 exact (from_old _ (fun mm=>lin3xs4_roots.first_root n0 z Kz P64 qB f mm F Fr) (proj2 (lin3xs4_roots.first_law n0 z Kz f F))).
Qed.
Theorem extra_direct : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> rootDirect n0 z.
Proof.
 intros NF Fu. destruct (lin3w18_pinch.root_front k C q7 (root_date k q7) ltac:(pose proof qB;lia)) as (f & Fr).
 exact (from_old _ (fun mm=>lin3xs4_roots.extra_root n0 z Kz P64 qB f mm NF Fu Fr) (proj2 (lin3xs4_roots.extra_law n0 z Kz f NF Fu))).
Qed.
Theorem void_direct : lin3e670_initial.rootEmpty k C -> rootDirect n0 z.
Proof.
 intro Em. destruct (lin3ex4_root.void_front n0 z Kz qB Em) as (g & Fg).
 exact (from_old _ (fun mm=>lin3xs4_roots.void_root n0 z Kz P64 qB g mm Em Fg) (proj2 (lin3xs4_roots.void_law n0 z Kz g Em))).
Qed.
Theorem even_direct : C mod 2=0 -> lin3xt2_even.evenBand k -> rootDirect n0 z.
Proof.
 intros Ev Bd mm St. exists (lin3xt2_even.evenR k). split;[|exact (lin3ya6_parts.even_B n0 q7 Ev (proj1 Bd))].
 exact (lin3xt2_even.even_walk n0 z mm Kz P64 qB ltac:(pose proof (lin3xv1_margin.root_margin3 k q7);lia) Ev Bd (vis mm St)).
Qed.
Theorem one_direct : C mod 4=1 -> lin3w43_root.highPrice k C -> (contact k<=lin3e9_unit.AP (dP (lowD k 3)))%Z -> (contact k<=6*X)%Z -> rootDirect n0 z.
Proof.
 intros M Pr XA X6 mm St. exists (ofOld n0 (lin3xs4_roots.occR n0 F1)). split;[|exact (lin3ya6_parts.occ_one_B n0 q7 M Pr)].
 exact (lin3ya6_two.occ_walk n0 z Kz P64 F1 mm XA (or_introl (conj M X6)) (or_introl (conj M eq_refl)) St).
Qed.
End Law.
End lin3ya6_proot.

Module lin3ya6_class.
(* The classes of the roots of a pinch or fold level: rootDirect and rootAgain of lin3ya6_proot.
   cascade_B, rung_B : the ladder's visit over any bottom, as a RootLawB. Its landing never touches row two, so at C = 3 mod 4 the ladder root is direct
   (front FV). ladder_one_direct, ladder_three_direct, high_direct, edge_again : the parts by band. root_classes : every root is direct, or again (C = 3
   mod 4, 4 contact <= 23 X), or in one of the four bands of ROOTGAP, which lin3ya6_level6.root_classes11 also covers. *)
(* The ladder over any bottom: only the arrival at the root and its rear are used, not the shape secondOut k C U. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow
 lin3e525_tick lin3e227_upper lin3e15_ucls lin3e570_row lin3e774_residue lin3e38_sz lin3e38_lvl lin3e573_order lin3e594_prefix lin3e668_law
 lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields
 lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e323_land lin3e664_solid lin3e544_head lin3e530_ledger lin3b1_jump lin3e35_hcr
 lin3e35_kap lin3e15_cross lin3r13_tlaw lin3xu2_core lin3xu2_row lin3xu2_root.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Opaque KR lin3h15_e504_hist.due lin3xd0_row.shortScan highScan lin3e9_unit.AP.
Definition backB (back:nat -> Z -> N -> list run -> list run) k (B:list run) : list run :=
 let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in match a with Some g => back P (contact k) g (runsB P b B) | None => [] end.
Local Open Scope Z_scope.
Lemma rootB_from n B c back : let k:=level n in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 (6<=k)%nat -> (C mod 2=1)%nat -> lin3xi2_seed.atRootB n B c ->
 lastPaid P a rs=contact k -> removelast (newL P a rs)=saved d r (S C) m -> intact d r (S C) m ->
 (forall g R,lin3e776_enough.enoughSlot P g -> walks P a [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P a rs)),None,None)] (back P (contact k) g R)) ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (backB back k B) dst.
Proof.
 intros k C d r m P a rs K Odd (Arr & Rear & _) LP RL New Walks. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 destruct (landed_fields n C c B K F Arr Rear) as (G & a0 & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (lin3exk_root.slots_fee k C K F L12 Odd) as (g & b1 & S1 & Fee). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a0 b.
 change (upperP k) with P in Fee,At.
 pose proof (Walks g (runsB P b1 T) Fee) as Up. rewrite RL in Up. fold a in Up.
 pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. unfold a in Up. rewrite Cash in Up.
 assert (At2:onRoot n (runsB P b1 T) C [(gapsOf P rs++[sixGap P],Some g,None)] c) by exact At.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) (runsB P b1 T) C _ c _ _ (root_room' n C K F) At2 Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold backB. fold C. rewrite S2. change (upperP k) with P. rewrite <-Out. reflexivity.
Qed.
Theorem cascade_B n B c j : let k:=level n in let P:=upperP k in
 (6<=k)%nat -> (rootDate k mod 2=1)%nat -> (k+5+j<P)%nat -> contact k<=AP P -> onStrip P j (contact k) -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (backB (fun P=>cascadeBack P j) k B) dst.
Proof.
 intros k P K Odd J Cap On At. pose proof (root_date k K) as F.
 destruct (lin3exk_root.short_scan k (rootDate k) K F Odd Cap) as (Scan & LP & RL & New).
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (rootB_from n B c _ K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.cascade_low k 3 _ _ g R j ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W.
 exact (W Res On Fee).
Qed.
Local Open Scope nat_scope.
Theorem rung_B n0 j f : let k:=level (S n0) in 6<=k -> rootDate k mod 2=1 -> k+5+j<upperP k -> (contact k<=AP (upperP k))%Z -> onStrip (upperP k) j (contact k) ->
 lin3ya6_parts.RootLawB n0 (lin3xv7_root.casR k j f).
Proof.
 intros k K Odd J Cap On B c At. destruct (cascade_B (S n0) B c j K Odd J Cap On At) as (mid & R1 & (R & w & On' & Kp)). fold k in On',Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (backB (fun P=>cascadeBack P j) k B) mid).
 { exists R,w. split;[exact On'|]. fold k. rewrite <-(lin3x05_slot.mark_odd _ Odd). exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 exact S2.
Qed.
Section Classes.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation rootDirect := lin3ya6_proot.rootDirect.
Local Notation rootAgain := lin3ya6_proot.rootAgain.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma c7 : 6<=k. Proof. clear - Kz. lia. Qed.
Theorem ladder_one_direct : C mod 4=1 -> (contact k<=AP P)%Z -> (352*X<15*A)%Z -> rootDirect n0 z.
Proof.
 intros M Cap Lo mm St. pose proof c7 as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_one _ M) as O.
 assert (Ex:exists j,j<=2 /\ onStrip P j (contact k)) by (destruct (lin3xv7_cover.rung_of n0 z Kz O Cap Lo) as [(_ & Q)|(_ & Q)];[exists 0|exists 1];(split;[lia|exact Q])).
 destruct Ex as (j & J & On). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2). exists (lin3xv7_root.casR k j F1). split.
 - exact (lin3xv7_root.rung_walk n0 z mm j Kz P64 BC M J1 J2 Cap On (lin3ya6_proot.vis n0 z mm St)).
 - exact (rung_B n0 j F1 K O J1 Cap On).
Qed.
Theorem ladder_three_direct : C mod 4=3 -> (contact k<=AP P)%Z -> (352*X<15*A)%Z -> (150*A<=3999*X \/ 472*X<15*A)%Z -> rootDirect n0 z.
Proof.
 intros M Cap Lo W mm St. pose proof c7 as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_three _ M) as O.
 destruct (lin3xv7_root.root_nums k K O) as (Rg & _ & _ & X3 & _).
 assert (Ex:exists j,j<=2 /\ onStrip P j (contact k) /\ (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*lin3e774_residue.scale P)%Z).
 { destruct (lin3xv7_cover.rung_of n0 z Kz O Cap Lo) as [(H & Q)|(H & Q)].
   - exists 0. split;[lia|]. split;[exact Q|]. assert (E1:lowered P 0 (contact k)=contact k) by (unfold lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *. lia.
   - exists 1. split;[lia|]. split;[exact Q|]. exact (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(pose proof (proj1 Rg);lia) X3 Cap Q (le_n _)). }
 destruct Ex as (j & J & On & Wj). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2). exists (lin3xv7_root.casR k j FV). split.
 - exact (lin3xv7_three.rung_walk_three n0 z mm j Kz P64 BC M J1 J2 Cap On Wj (lin3ya6_proot.vis n0 z mm St)).
 - exact (rung_B n0 j FV K O J1 Cap On).
Qed.
Theorem high_direct : C mod 4=1 -> (16*X<A)%Z -> (15*A<=352*X)%Z -> rootDirect n0 z.
Proof.
 intros M Lo Hi. pose proof c7 as K. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 pose proof (lin3xv2_cover.X_big n0 z Kz) as XB. pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V. pose proof (proj1 (proj2 V)) as Reg.
 assert (Sc:dP (lin3e257_measured.lowD k 3)=P) by (symmetry;exact (lin3i08_join.root_scale k)).
 pose proof (lin3ya6_k3.contact_pos k K (lin3xv7_cover.odd_one _ M)) as X1.
 assert (Pr:lin3e773_lower.retryPrice (lin3e257_measured.lowD k 3) (contact k)).
 { split;[exact X1|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. split;lia. }
 exact (lin3ya6_proot.one_direct n0 z Kz P64 M (conj (lin3xv7_cover.odd_one _ M) Pr) (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr)) ltac:(lia)).
Qed.
Theorem edge_again : C mod 4=3 -> (4*contact k<=23*X)%Z -> rootAgain n0 z.
Proof.
 intros M H mm St. pose proof c7 as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv7_root.root_nums k K (lin3xv7_cover.odd_three _ M)) as (Rg & _ & _ & X3 & X0).
 pose proof (proj1 Rg) as B.
 assert (Hl:(15*A<=352*X)%Z) by (pose proof (lin3xv7_cover.small_level P B) as Sm;lia).
 pose proof (lin3ya6_k3.three_price k K M Hl) as Pr.
 exists (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 FE)). split;[reflexivity|]. split.
 - exact (lin3xv7_slot.three_walk n0 z mm Kz P64 BC M (proj2 (proj2 Pr)) Hl (lin3ya6_proot.vis n0 z mm St)).
 - apply (lin3ya6_parts.occ_three23_B n0 K M Pr). cbv zeta.
   change (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C (lin3e259_index.markerAt 2 C)) with (contact k).
   assert (E4:exists y,(X=16*y)%Z) by (exists (4^Z.of_nat (P-2))%Z;replace (Z.of_nat P) with (2+Z.of_nat (P-2))%Z by lia;apply Z.pow_add_r;lia).
   destruct E4 as (y & Ey). set (Y:=X) in *. assert (D:(4*contact k+4<=23*Y)%Z) by lia.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (256*Y) ltac:(lia) D) as D2. replace (256*Y*(4*contact k+4))%Z with (1024*Y*contact k+1024*Y)%Z in D2 by ring. replace (256*Y*(23*Y))%Z with (5888*(Y*Y))%Z in D2 by ring. lia.
Qed.
Definition ROOTGAP : Prop := lin3xv2_cover.GAP_mid_one k \/ lin3xv7_cover.GAP_occ_three4 k \/ lin3xv2_cover.GAP_miss_odd k \/ lin3xv2_cover.GAP_miss_even k.
Theorem root_classes : rootDirect n0 z \/ (C mod 4=3 /\ (4*contact k<=23*X)%Z /\ rootAgain n0 z) \/ ROOTGAP.
Proof.
 pose proof c7 as K. pose proof (lin3xv2_cover.X_big n0 z Kz) as XB. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0. unfold ROOTGAP.
 destruct (lin3xv2_cover.first_dec k C) as [F|NF];[left;exact (lin3ya6_proot.first_direct n0 z Kz P64 F)|].
 assert (Fu:lin3e696_last.rootFull k C <-> (lin3e227_upper.tollL P<=contact k)%Z) by (unfold lin3e696_last.rootFull,contact;cbv zeta;rewrite lin3i08_join.root_scale;reflexivity).
 destruct (Z_le_gt_dec (lin3e227_upper.tollL P) (contact k)) as [T|T];[left;exact (lin3ya6_proot.extra_direct n0 z Kz P64 NF (proj2 Fu T))|].
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 - destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA];[left;exact (lin3ya6_proot.void_direct n0 z Kz P64 (conj Ev XA))|].
   destruct (Z_le_gt_dec (100*contact k) (1066*X)) as [B|B];[left;apply (lin3ya6_proot.even_direct n0 z Kz P64 Ev);split;[split;lia|exact B]|].
   do 5 right. split;[exact Ev|split;lia].
 - assert (O:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
   destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA];[|do 4 right;left;split;[exact O|split;lia]].
   destruct (lin3xv2_cover.odd_mod4 n0 z Kz O) as [M|M].
   + destruct (Z_le_gt_dec (15*A) (352*X)) as [H|H];[|left;exact (ladder_one_direct M XA ltac:(lia))].
     destruct (Z_le_gt_dec A (16*X)) as [A16|A16];[|left;exact (high_direct M ltac:(lia) H)].
     destruct (lin3xt7_root.occ_tri k O ltac:(unfold lin3e772_index.chargeAt;cbv zeta;rewrite lin3i08_join.root_scale;exact A16)) as [L|[Mi|H1]].
     * destruct (lin3x05_case.case_one k K M L) as (Cs & X4). left. exact (lin3ya6_proot.one_direct n0 z Kz P64 M (lin3ya6_one.low_high k K L) (lin3x05_guard.case_cap k K Cs) ltac:(lia)).
     * do 2 right. left. split;[exact M|]. unfold lin3w22_mid.midBand,lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt in Mi. rewrite lin3i08_join.root_scale in Mi. exact Mi.
     * destruct (lin3w43_level.high_facts k K M H1) as (Pr & XA' & X4). left. exact (lin3ya6_proot.one_direct n0 z Kz P64 M Pr XA' ltac:(lia)).
   + destruct (Z_le_gt_dec (4*contact k) (23*X)) as [H0|H0];[right;left;exact (conj M (conj H0 (edge_again M H0)))|].
     destruct (Z_le_gt_dec (15*A) (352*X)) as [H|H];[do 3 right;left;split;[exact M|left;split;[lia|exact H]]|].
     destruct (Z_le_gt_dec (150*A) (3999*X)) as [H1|H1];[left;exact (ladder_three_direct M XA ltac:(lia) (or_introl H1))|].
     destruct (Z_le_gt_dec (15*A) (472*X)) as [H2|H2];[do 3 right;left;split;[exact M|right;split;[lia|exact H2]]|].
     left. exact (ladder_three_direct M XA ltac:(lia) (or_intror (Z.gt_lt _ _ H2))).
Qed.
End Classes.
End lin3ya6_class.
