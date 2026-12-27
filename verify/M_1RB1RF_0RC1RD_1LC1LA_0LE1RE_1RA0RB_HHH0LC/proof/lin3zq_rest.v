From L3 Require Import c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb d16_to_z07_low d40_to_r20_jumpc e101_to_e121_lev e105_to_e107_skel
 e111_to_e612_bound e123_to_e707_start e12_to_e17_bval e202_to_i05_turn e22_to_e122_dig e22_to_e55_even e26_to_e485_digits e33_to_e115_p10
 e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e54_to_e121_law e56_to_e57_ev e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq
 e76_to_e121_irr e77_to_perf_ta e79_to_e455_front e84_to_zq_form e87_to_e608_exact e93_to_e612_life e98_to_e130_ind f02_to_zq_fold.
(* The room behind the fourth level, without its digits. From the exact sweep of the folded remainder (lin3zq_state.swept):
   spare = 0 mod 4 and spare <= 2^2100000, 2^2000000 <= spare. The length of the remainder and its class are read off the boxes. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3d14_kappa lin3e35_kap lin3e36_res lin3e123_chk lin3e93_sweep lin3f07_parent lin3zq_rear
 lin3zq_left lin3zq_state.
Import lin3k_phi lin3t_round lin3b1_jump lin3s7_blk lin3r20_round lin3d14_kappa lin3d16_comp lin3d16_bc lin3e58_eb lin3e35_cst lin3e48_abse
 lin3e22_fam lin3e17_val lin3e35_kap lin3e36_res lin3e56_memo lin3e72_ind lin3e96_ind lin3e105_skel lin3e107_cfold lin3e109_cst lin3e51_sweepv
 lin3e111_item lin3e111_conv lin3e111_marg lin3e112_cls lin3e112_join lin3e121_c0 lin3e121_ind lin3e123_tg lin3e123_chk lin3e93_sweep lin3e130_cy
 lin3e395_class lin3e395_five lin3e395_range lin3e405_last lin3e406_items lin3f07_parent lin3f07_class lin3z07_low lin3e37_lean lin3e51_vseg
 lin3zq_rear lin3zq_tail lin3zq_read lin3zq_left lin3zq_state.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation p4 := lin3e93_sweep.p4.
(* the class of the parts that do not depend on the remainder *)
Lemma cells4 : clS (scE 1 Fb4) (WcE 1)=Z.to_nat 27467.
Proof.
 cbn [clS]. rewrite (proj1 sizes4). apply Nat2Z.inj. apply Z.eqb_eq. vm_cast_no_check (eq_refl true).
Qed.
Lemma home4 : hOf 4 482 mod 4=1 /\ hOf 4 482<=2^8000.
Proof. split;[apply Z.eqb_eq|apply Z.leb_le];vm_cast_no_check (eq_refl true). Qed.
Lemma low4 : lowB 0 (N.of_nat (S (11765+8))) (baseF (lin3b1_jump.FE (S (11765+8)) t1))
 (6*(N.of_nat 11765+N.of_nat 8)+17+(N.of_nat 11765+cellsW (lin3b1_jump.blkN 8 (lin3b1_jump.LpN 8-(1+N.of_nat 11765)))))%N (tlen tE)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma low_shift g b c PF e : (g mod 4=0)%Z -> (0<=g)%Z -> lowB 0 PF b c e=true -> lowB (Z.to_N g) PF b c e=true.
Proof. unfold lowB. intros G H L. apply Z.eqb_eq in L. apply Z.eqb_eq. rewrite Z2N.id by exact H. lia. Qed.
Lemma cost_gen4 p q t m x Fb g : g mod 4=0 -> 0<=g -> c0cost p q x Fb<=g -> (2*p+4+q+2=S (m+t))%nat -> (1+N.of_nat m<=LpN t)%N -> (1<=m+t)%nat ->
 lowB 0 (N.of_nat (S (m+t))) (baseF (lin3b1_jump.FE (S (m+t)) t1)) (6*(N.of_nat m+N.of_nat t)+17+(N.of_nat m+cellsW (lin3b1_jump.blkN t (lin3b1_jump.LpN t-(1+N.of_nat m)))))%N (tlen tE)=true ->
 Z.of_nat (Z.to_nat (g-c0cost p q x Fb)) mod 4=0.
Proof.
 intros G P C S5 F O L.
 pose proof (rear_gen (Z.to_N g) (Z.to_N (g-c0cost p q x Fb)) p q t m x Fb ltac:(rewrite Z2N.id by exact P;reflexivity) ltac:(rewrite Z2N.id by exact P;exact C) S5 F O (low_shift _ _ _ _ _ G P L)) as R.
 rewrite Z2N.id in R by lia. rewrite Z2Nat.id by lia. exact R.
Qed.
Lemma size4 : (2*lp (seqL 2)+4+S (qE 1)+2=S (11765+8))%nat.
Proof. rewrite (proj1 sizes4),lin3e84_seq.lp_S,lin3e84_i2.lp2_eq. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.
Lemma cost_low g : g mod 4=0 -> costL 1 Fb4<=g -> Z.of_nat (Z.to_nat (g-costL 1 Fb4)) mod 4=0.
Proof.
 intros G C. exact (cost_gen4 _ _ 8 11765 _ _ g G (Z.le_trans _ _ _ (Z.lt_le_incl _ _ (costL_pos 1 Fb4 eq_refl)) C) C size4 fit5 pos5 low4).
Qed.
Lemma home_odd m n k : Nat.even m=false -> nnL m=n -> (S m+2)%nat=k -> hE m=hOf k n.
Proof. intros E <- <-. unfold nnL. rewrite E. reflexivity. Qed.
Lemma home_eq : hE 1=hOf 4 482.
Proof. exact (home_odd 1 482 4 eq_refl lin3zq_state.right4 eq_refl). Qed.
Lemma hand4 q : lin3e58_hand.hcost q=0%nat \/ lin3e58_hand.hcost q=4%nat.
Proof. unfold lin3e58_hand.hcost. destruct (snd _);[right|left];reflexivity. Qed.
Lemma front_gen m Fb h B q : Nat.even m=false -> hE m=h -> h mod 4=1 -> h<=B -> qE m=q -> Z.of_nat q<=4000 ->
 Z.of_nat (GE m Fb) mod 4=1 /\ Z.of_nat (GE m Fb)<=B /\ kEB m Fb mod 4=1 /\ kEB m Fb<=100000.
Proof.
 intros Em Eh H1 H2 Q Q2.
 pose proof (eb_seq m Fb Em) as K. cbv zeta in K. destruct K as (K1 & _ & _ & K4 & _ & _ & K7 & _). pose proof (proj2 (aEB_closed m Fb Em)) as Ke.
 pose proof (hand4 (qE m)) as H. rewrite Eh in K1|-*.
 assert (D:0<4*4^Z.of_nat (qE m)) by (apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 rewrite Ke,Q. rewrite Q in K1,K4,H,D. clear Ke. revert K1 K4 K7 H D. generalize (IE m Fb),(LamL m Fb),(lp (seqL m)),(lin3e58_hand.hcost q),(4*4^Z.of_nat q).
 intros i L l c D K1 K4 K7 H D0. repeat split;lia.
Qed.
Lemma front4 : Z.of_nat (GE 1 Fb4) mod 4=1 /\ Z.of_nat (GE 1 Fb4)<=2^8000 /\ kEB 1 Fb4 mod 4=1 /\ kEB 1 Fb4<=100000.
Proof. exact (front_gen 1 Fb4 _ _ _ eq_refl home_eq (proj1 home4) (proj2 home4) (proj1 sizes4) (proj1 (Z.leb_le (Z.of_nat 3923) 4000) eq_refl)). Qed.
Lemma ggR_low m Fb len P f c : clS (scE m Fb) (WcE m)=Z.to_nat c -> 0<=c -> ggR m Fb len (KV,[],P,f)=
 c+Z.of_nat (GE m Fb)+(Z.of_nat len+f)-4*Z.of_nat P-22+kEB m Fb-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m).
Proof. intros E C. unfold ggR,endGap. rewrite E,!Nat2Z.inj_add,Z2Nat.id by exact C. lia. Qed.
Lemma room_sums G k L q len f P c co p : G mod 4=1 -> k mod 4=1 -> c mod 4=3 -> (len+f) mod 4=1 -> G<=p -> k<=100000 -> 100000<=p -> c<=100000 ->
 len<=65536*p -> f<=4*p -> 0<=P -> 0<=L -> 0<=q -> 0<co ->
 (c+G+(len+f)-4*P-22+k-8*L-4*q) mod 4=0 /\ c+G+(len+f)-4*P-22+k-8*L-4*q-co<=131072*p.
Proof. intros. split;lia. Qed.
(* the reading of the boxes: what can be counted, how long it can be, and the class *)
Definition boxes5 (r : rest4) : list itb := boxM m34::boxM (L6K 4)::boxes4 r.
Definition rest_test (P : N) (r : rest4) : bool :=
 (forallb can_count (boxes5 r) && forallb (item_check P) (boxes5 r) && forallb (segment_check P) (map boxS (a_last r)) &&
  (limit (boxes5 r) (map boxS (a_last r))<=?65536) && (mark (boxes5 r) (map boxS (a_last r))=?1) &&
  forallb posO (a_new r) && forallb (N.ltb 0) (a_gaps r) && forallb posO (a_old r) && forallb posS (a_last r) &&
  (8000<=?P)%N)%bool.
Lemma p4_two z : lin3e93_sweep.p4 z=2^(2*Z.of_nat z).
Proof. unfold lin3e93_sweep.p4. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mul_1_l. Qed.
Lemma big_p4 P : (8000<=P)%N -> 2^8000<=p4 (N.to_nat P) /\ 100000<=p4 (N.to_nat P).
Proof.
 intro H. assert (B:2^8000<=p4 (N.to_nat P)) by (rewrite p4_two;apply Z.pow_le_mono_r;lia).
 split;[exact B|]. apply Z.le_trans with (2:=B). apply Z.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Lemma mark_top k q f cc m : 0<=cc -> Mg (k,[],q,f) m -> cc*zl (k,[],q,f)<=UU*m -> f<=4*p4 q.
Proof.
 intros C M Mm. pose proof (p4_pos q) as Pp. cbn [Mg zl] in *. pose proof UU_pos as U.
 assert (M0:0<=m). { apply (Z.mul_le_mono_pos_l 0 m UU U). rewrite Z.mul_0_r. eapply Z.le_trans;[|exact Mm]. apply Z.mul_nonneg_nonneg;lia. }
 lia.
Qed.
Theorem spare_box P r len st : rest_test P r=true -> swept P r len st -> costL 1 Fb4<=ggR 1 Fb4 len st ->
 Z.of_nat (spare 1 Fb4 len st) mod 4=0 /\ Z.of_nat (spare 1 Fb4 len st)<=131072*p4 (N.to_nat P).
Proof.
 intros T ((rho & cc & Hc & Fi) & _ & g' & Bg & El & Sw) Co. unfold rest_test in T.
 apply andb_prop in T as [T T10]. apply andb_prop in T as [T T9]. apply andb_prop in T as [T T8]. apply andb_prop in T as [T T7]. apply andb_prop in T as [T T6].
 apply andb_prop in T as [T T5]. apply andb_prop in T as [T T4]. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2].
 apply Z.leb_le in T4. apply Z.eqb_eq in T5. apply N.leb_le in T10.
 assert (Bx:Forall2 inItB (XM m34::XM (L6K 4)::its4 r) (map toIt (boxes5 r))).
 { unfold boxes5. cbn [map]. constructor;[apply box_num;vm_cast_no_check (eq_refl true)|]. constructor;[apply box_num;vm_cast_no_check (eq_refl true)|].
   unfold its4,boxes4. rewrite !map_app. apply Forall2_app;[exact (box_items _ T6)|]. apply Forall2_app;[exact (gaps_boxes _ T7)|exact (box_items _ T8)]. }
 pose proof (box_segs _ T9) as Sg.
 pose proof (combined P _ _ _ _ g' ltac:(lia) T2 T3 T4 Bx Sg Bg) as Up. cbn [app] in Up. rewrite <-El in Up.
 destruct st as [[[k Hd] q] f]. destruct Fi as ((-> & L & -> & _) & m & M & Mm). destruct Hd;[|discriminate L].
 change (XM m34::XM (L6K 4)::its4 r++[XO (OA (expand (a_last r)) g')]) with ((XM m34::XM (L6K 4)::its4 r)++[XO (OA (expand (a_last r)) g')]) in El,Sw.
 pose proof (sweep_cancel _ _ _ _ _ _ _ Sw) as Cl. rewrite <-El,(span_mod _ _ _ _ T1 Bx Sg),T5 in Cl.
 pose proof (mark_top _ _ _ _ _ (Z.le_trans _ _ _ (proj1 (Z.leb_le 0 268435456) eq_refl) Hc) M Mm) as F1.
 destruct front4 as (F2 & F3 & F4 & F5).
 destruct (big_p4 P T10) as (B & B2).
 pose proof (ggR_low 1 Fb4 len (N.to_nat P) f 27467 cells4 (proj1 (Z.leb_le 0 27467) eq_refl)) as Eg.
 pose proof (costL_pos 1 Fb4 eq_refl) as C0.
 destruct (room_sums _ _ (Z.of_nat (Lp (qE 1))) (Z.of_nat (qE 1)) _ f (Z.of_nat (N.to_nat P)) 27467 _ _ F2 F4 eq_refl Cl (Z.le_trans _ _ _ F3 B) F5 B2
   (proj1 (Z.leb_le 27467 100000) eq_refl) Up F1 (Zle_0_nat _) (Zle_0_nat _) (Zle_0_nat _) C0) as (R1 & R2).
 rewrite <-Eg in R1,R2. unfold spare. split;[exact (cost_low _ R1 Co)|]. rewrite Z2Nat.id;[exact R2|exact (proj2 (Z.le_0_sub _ _) Co)].
Qed.
Lemma rear_box (g : nat) P : (1000016<=P)%N -> (P<=1049000)%N -> 1024*p4 (N.to_nat P-21)<=Z.of_nat g -> Z.of_nat g<=131072*p4 (N.to_nat P) -> Z.of_nat g mod 4=0 -> rear_ok (N.of_nat g).
Proof.
 intros P1 P2 L U M. rewrite p4_two in L,U.
 assert (E1:2000000<=10+2*Z.of_nat (N.to_nat P-21)) by (clear - P1;lia). assert (E2:17+2*Z.of_nat (N.to_nat P)<=2100000) by (clear - P2;lia).
 replace 1024 with (2^10) in L by reflexivity. replace 131072 with (2^17) in U by reflexivity.
 rewrite <-Z.pow_add_r in L,U by (clear;lia).
 pose proof (Z.pow_le_mono_r 2 2000000 (10+2*Z.of_nat (N.to_nat P-21)) (eq_refl : 0<2) E1) as L2.
 pose proof (Z.pow_le_mono_r 2 (17+2*Z.of_nat (N.to_nat P)) 2100000 (eq_refl : 0<2) E2) as U2.
 pose proof (Z.le_trans _ _ _ L2 L) as L3. pose proof (Z.le_trans _ _ _ U U2) as U3. clear L U L2 U2.
 split.
 - rewrite N.shiftl_1_l. apply N2Z.inj_le. rewrite N2Z.inj_pow,nat_N_Z. exact L3.
 - Local Transparent cap5. unfold cap5. rewrite N.shiftl_1_l. apply N2Z.inj_le. rewrite N2Z.inj_pow,nat_N_Z. exact U3.
 - rewrite nat_N_Z. exact M.
Qed.
Lemma spare_costs P r len st : swept P r len st -> costL 1 Fb4<=ggR 1 Fb4 len st.
Proof.
 intros (_ & L & _). unfold spare in L. pose proof (p4_pos (N.to_nat P-21)) as Pp. revert L Pp.
 generalize (p4 (N.to_nat P-21)),(costL 1 Fb4),(ggR 1 Fb4 len st). intros p c g L Pp. lia.
Qed.
(* from a run that ends in a state which passes the test *)
Theorem state_rear e fuel ps P x src : src -[lin3r_rules.tm]->* lin3s14_ltape.sdenL x -> state_test (rest_test P) e fuel ps P x=true -> (1000016<=P)%N -> (P<=1049000)%N ->
 exists rear,rear_ok rear /\ opened 1 Fb4 (N.to_nat rear) (lin3e52_even.fzV (N.to_nat P) 0inf) src.
Proof.
 intros R T P1 P2. destruct (state_opens _ _ _ _ _ _ _ R T) as (r & len & st & M & O & S).
 destruct (spare_box P r len st M S (spare_costs P r len st S)) as (B1 & B2).
 exists (N.of_nat (spare 1 Fb4 len st)). split;[exact (rear_box _ P P1 P2 (proj1 (proj2 S)) B2 B1)|]. rewrite Nat2N.id. exact O.
Qed.
