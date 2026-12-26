(* lin3xv7_slot (lin3xv7, 2026-12-25): THE SLOT BEHIND THE C = 3 ROOT, for every contact below the ladder (15 A <= 352 X, about x <= 88/15 X), instead of 2 x <= 11 X.
   The slot holds one gap, the token of the root's contact.  It falls linearly to 0 exactly at 15 A = 352 X, the edge where the ladder starts (edge_poly: 22 f - 30 r >= 11520 X P there).
   lin3x93_wide.wide_bandW asks for the gap to be a fresh marker of the NEXT frame (5/4 of 4^(Pnx P)); that ends near 5.55 X.  The pass that reads it does not need this:
   it needs the gap to pay the register's size only (lin3xs6_z_e714_step.bank_marker), and X <= gap is enough (edge_token).
   three_walk: the root part's walk at C = 3 over the slot, one visit or two, for 15 A <= 352 X. *)
From L3 Require lin3xv7_root lin3xs4_product lin3xs4_roots lin3e729_slots lin3x05_carry lin3x05_slot lin3x05_one lin3ya8_z_xt2_prod lin3ya8_z_xu3_core lin3xs6_z_f23_read lin3xs6_z_e714_reserve lin3xs6_z_e714_step lin3xs6_z_v13_slot lin3xs6_z_i42_link lin3xs6_z_f10_guard lin3xs4_parts lin3e83_law lin3x05_guard lin3i03_meter lin3e720_land lin3e707_cost lin3f27_link lin3xv7_num.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly.
From L3 Require Import lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e669_origin lin3e715_saved lin3e221_loop lin3e671_law lin3e259_index lin3e548_cut lin3e720_land lin3e724_origin lin3e668_law lin3e505_pay lin3e557_fields lin3e714_train lin3e27_geo lin3e257_gate lin3i09_slots lin3e549_second lin3e549_bounds lin3e507_seq lin3e551_gap lin3e38_k2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
 replace ((1024*w)*(1024*w)) with (1048576*(w*w)) in Y by ring. assert (W2:1000*w<=w*w) by (apply Z.mul_le_mono_nonneg_r;lia).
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
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in E by (unfold pc3;lia).
 split.
 - rewrite (p4_eq P). exact (edge_poly (4^Z.of_nat P) _ (2*Z.of_nat P+3) (Z.of_nat P) _ _ _ _ A (third_ff P) ltac:(pose proof (proj1 L);lia) eq_refl Sm Low High Size (next_y P) E).
 - assert (F:FF (pc3 P) mod 4=0) by (rewrite third_ff;lia).
   assert (D:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;lia).
   exact (token_res _ _ _ _ _ _ _ _ F S0 (og_digit P R M) D Digit E).
Qed.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e107_cfold lin3e111_marg lin3i03_meter lin3e714_reserve lin3e735_full.
Local Opaque BQ.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
(* the slot itself: one gap G, X <= G <= 64 * 4^(Pnx P), G = 3 mod 4 *)
Theorem slot_edge k : 7<=k -> rootDate k mod 4=3 -> (0<=contact k)%Z -> (contact k mod 4=3)%Z -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z ->
 exists m G,lin3e720_land.slots k (S (rootDate k))=(m,G,None,None) /\ rN G=3 /\ (p4 (upperP k)<=Z.of_N G<=64*p4 (Pnx (upperP k)))%Z.
Proof.
 intros K M X0 X3 W. set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F. pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 pose proof (lin3x05_carry.slots_next k C L12 M) as Sl. cbv zeta in Sl. set (u:=S (finalCall C)) in *. set (e:=rootAge u).
 pose proof (lin3x05_carry.call_date C L12 M) as CD. fold u in CD.
 assert (EC:C=2*e+3) by (rewrite CD;unfold callDate,e,rootAge;lia).
 assert (Mk:S (S e)=mk2 C) by (rewrite EC;unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia).
 pose proof (lin3x05_carry.over_token k u ltac:(lia)) as T. cbv zeta in T. fold e in T. rewrite <-CD,Mk in T.
 assert (Xe:exitPay k C (mk2 C)=contact k) by (unfold lin3x05_guard.contact,exitPay;rewrite <-(bottom_cash k C ltac:(lia));reflexivity).
 rewrite Xe in T.
 assert (Eb:earlyPrice (upperP k) (exitPay k (2*e+1) (S e))).
 { replace (S e) with (mk2 (2*e+1)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 0);lia). exact (earlier k C (2*e+1) K F ltac:(unfold e,rootAge;lia) ltac:(lia)). }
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
Lemma read_gap P G y s : 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (lin3f27_link.FE,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros L G3 Gb Y Lim H. set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S y) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 assert (Mk:exists a,lin3e93_sweep.vmk s G=Some a /\ lin3xs6_z_e714_reserve.margin (9+1) (p4 Q) lin3e93_sweep.KE 1 (S y) (rN G) a).
 { destruct H as [H|H].
   - pose proof (lin3xs6_z_f23_read.lift_any 9 (p4 P) Q lin3e93_sweep.KE 1 y 3 s ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3xs6_z_e714_step.bank_marker (9+1) (p4 Q) lin3e93_sweep.KE 1 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)).
   - pose proof (lin3xs6_z_f23_read.lift_any 9 (p4 P) Q lin3e93_sweep.KV 1 (S y) 3 s ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
     exact (lin3xs6_z_v13_slot.rejoin_any (9+1) (p4 Q) 1 (S y) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E & V). rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 1 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
Local Notation occE n0 := (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Theorem three_walk n0 z mm : let k:=level (S n0) in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> (contact k<=AP (upperP k))%Z ->
 (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z -> lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (occE n0).
Proof.
 intros k Kz P64 BC M Cap W V. assert (K:7<=k) by lia.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0). pose proof (proj1 Rg) as Big.
 destruct (slot_edge k K M X0 X3 W) as (m & G & Sl & G3 & Gb).
 unfold lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF]. fold k. rewrite (lin3x05_slot.mark_odd _ Odd).
 apply (lin3xv7_root.walk_bottom n0 z mm _ lin3f27_link.FE 1 Kz P64 BC Odd Cap ltac:(lia));[|exact V].
 intros y s Y Lim Fr. destruct (read_gap (upperP k) G y s ltac:(lia) G3 Gb Y Lim Fr) as (o & l & e & R1 & M1 & D1).
 exists o,l,e. split;[exact R1|]. split;[exact M1|]. intro X. unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv]. fold k. rewrite Sl. exact (D1 X).
Qed.
