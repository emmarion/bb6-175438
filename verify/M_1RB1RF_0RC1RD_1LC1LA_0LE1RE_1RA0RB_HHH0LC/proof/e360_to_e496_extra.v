(* 18 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle e108_to_xv8_fall e112_to_e216_room e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl
 e197_to_e356_size e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e33_to_e509_amount e35_to_e702_origin e361_to_h04_return e37_to_e127_toti
 e50_to_e87_run e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e360_limit.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3e196_short lin3e196_born lin3e38_lvk lin3e205_four
 lin3e205_arrival lin3e212_bill lin3e197_turn lin3e216_room lin3e213_train lin3e356_width lin3e360_gap lin3e360_pair lin3e354_birth lin3e214_end lin3e93_sweep
 lin3e208_value lin3e360_lower.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lead_cap ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*(arriveV ka i+p4 (S (baseE ka)))<=88*p4 (baseE ka).
Proof.
 intros H J. pose proof (value_identity ka i) as V. cbv zeta in V.
 destruct (start4 ka i H J) as (_ & _ & (A & _) & _).
 assert (K:p4 (baseE ka)=64*p4 (P0K ka)*p4 (P0K ka)).
 { replace (baseE ka) with (3+(P0K ka+P0K ka))%nat by (unfold baseE;lia).
   rewrite !p4plus. change (p4 3) with 64. ring. }
 pose proof (four_pos (P0K ka)).
 pose proof (Z.mul_nonneg_nonneg (p4 (P0K ka)) (atV ka i) ltac:(lia) ltac:(lia)).
 rewrite V,K. ring_simplify. lia.
Qed.
Lemma sent_band ka i c : (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 let z:=p4 (P0K ka) in
 (0<=sentE ka i c-arriveV ka i-p4 (S (baseE ka))<=300*z).
Proof.
 intros H J B z. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 rewrite fourS in N. unfold sentE,offsetE,z,baseE. fold u. lia.
Qed.
Lemma sent_big ka i c : (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c -> p4 (S (baseE ka))<=sentE ka i c.
Proof.
 intros H J B. pose proof (sent_band ka i c H J B) as D. cbv zeta in D. pose proof (high_value ka i H J). pose proof (four_pos (S (P0K ka))). lia.
Qed.
Lemma token_cap ka i c : (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c -> sentE ka i c<=6*p4 (baseE ka).
Proof.
 intros H J B. pose proof (PZ ka H). pose proof (lZ ka H). pose proof (lead_cap ka i H J). pose proof (sent_band ka i c H J B) as D. cbv zeta in D.
 pose proof (compare_p4 (S (S (S (S (S (S (P0K ka))))))) (baseE ka) ltac:(unfold baseE;lia)) as K. pose proof (four_pos (P0K ka)).
 rewrite !base_scale in K. rewrite ?fourS in *. unfold baseE in *. lia.
Qed.
End lin3e360_limit.

Module lin3e483_price.
Import lin3t_round lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e35_cst lin3e36_ar lin3e196_short lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma small_strength l W E A s :
  21 <= l -> 1 <= E -> 5*A+1=E ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  16*(4*cz l*W*E - 4*W + 2*s - 8)<=W*W.
Proof.
  intros Hl He Ha HW Hs. unfold cz in *.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  assert (C:64*((348+120*(3*l+1))*E)*W<=W*W) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma small_every_index ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 4*strength ka i<=p4 (P0K ka).
Proof.
 intros H I.
 assert (W:65536*((3*Z.of_N (lK ka)+1)*Z.of_N (16^N.of_nat i))<=Z.of_N (WK ka)).
 { pose proof (Pb_val ka H) as B. pose proof (lin3e36_res.lK_lin ka H) as L.
   unfold i0K in I.
   pose proof (Nat.Div0.mul_div_le ka 2).
   pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
   rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
   rewrite <- (uZ ka H). lia. }
 pose proof (small_strength _ _ _ _ _ (lZ ka H) (o_E1 ka i H I)
    (o_AE ka i H I) W (o_sZ ka i H)) as T.
 pose proof (WWZ ka H) as M. rewrite <-p4_eq,fourS in M. unfold strength. lia.
Qed.
Local Open Scope nat_scope.
Lemma strength_jump ka i : 3<=ka -> i+3<=i0K ka ->
 let z:=p4 (P0K ka) in
 (200<=atV ka (i+2)-atV ka i /\
  4*(atV ka (i+2)-atV ka i)<=z)%Z.
Proof.
 intros K J z. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (fresh_bounds ka (S i) K ltac:(lia)).
 pose proof (growth ka (S i) K ltac:(lia)).
 pose proof (growth ka (S (S i)) K ltac:(lia)).
 pose proof (gap_range ka i K ltac:(lia)).
 pose proof (gap_range ka (i+2) K ltac:(lia)).
 unfold atV. replace (i+2) with (S (S i)) in * by lia.
 unfold PbK in *. split;[lia|]. pose proof (small_every_index ka (S (S (S i))) K ltac:(lia)) as V. unfold z. lia.
Qed.
End lin3e483_price.

Module lin3e364_cost.
Import lin3e35_kap lin3e36_res lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e136_gap lin3e196_spill lin3e196_born lin3s7_blk lin3e136_d1
 lin3e89_arr lin3e9_inv lin3e354_birth lin3e106_kc lin3e108_end lin3e35_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma initial_charge ka c : (3<=ka)%nat -> birth_cost (P0K ka) c -> c=4%nat.
Proof.
 intros H B. pose proof (PZ ka H). pose proof (lZ ka H).
 rewrite (birth_round (P0K ka) c ltac:(lia) B).
 pose proof (cQ_gen (P0K ka) ltac:(lia)) as K.
 rewrite (kap3_P0K ka H),(kap2_P0 ka H) in K. lia.
Qed.
Lemma initial_cost ka i : (3<=ka)%nat ->
 costE (PbK ka) (strength ka i)=strength ka i+3*pZ ka+7.
Proof.
 intro H. unfold costE,PbK,pZ. rewrite (cOv_K ka H).
 unfold lin3r20_round.gB. rewrite lin3r20_round.blkS_0.
 cbn [cellsW ccl]. pose proof (kap1_P0K ka H) as K. unfold kapG in K. rewrite K. lia.
Qed.
Lemma old_word q : (1<=q)%nat ->
 Ew (W0 q)=p4 (S q)-2*Z.of_nat q-10-Z.of_N (kap q) /\ cellsW (W0 q)=kap q.
Proof.
 intro H. destruct (W0_facts q H) as (_ & _ & _ & _ & _ & E).
 pose proof (UKg_W0 q H). pose proof (UKg_gen q H) as G. rewrite LpN_eq in G. lia.
Qed.
End lin3e364_cost.

Module lin3e483_gap.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e38_lvk lin3e197_turn lin3e213_train lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap
 lin3e360_pair lin3e136_gap lin3e360_lower lin3e360_head lin3e483_price lin3e93_sweep lin3e360_limit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rebate ka i y j :=
 (Z.of_nat (gap4 ka (i+2) y j)-arriveV ka (i+2)-bk (baseE ka) 0)%Z.
Lemma amplify_difference (a b x y t z v:Z) :
 (0<=z -> 15*(a+t)=v-480*z*x-112 -> 15*(b+t)=v-480*z*y-112 ->
  200<=y-x -> 6400*z<=a-b /\ (4*(y-x)<=z -> a-b<=8*z*z))%Z.
Proof.
 intros P A B D.
 assert (G:(a-b=32*z*(y-x))%Z) by (ring_simplify in A; ring_simplify in B; ring_simplify; lia).
 rewrite G. split.
 - replace (6400*z)%Z with (32*z*200)%Z by ring. apply Z.mul_le_mono_nonneg_l;lia.
 - intros L. replace (32*z*(y-x))%Z with (8*z*(4*(y-x)))%Z by ring.
   apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma jump_amount ka i : 3<=ka -> i+3<=i0K ka ->
 let z:=p4 (P0K ka) in
 (6400*z<=arriveV ka i-arriveV ka (i+2) /\
  (arriveV ka i-arriveV ka (i+2)<=8*z*z))%Z.
Proof.
 intros K J z. destruct (strength_jump ka i K J) as (L & U).
 pose proof (four_pos (P0K ka)) as P.
 destruct (amplify_difference _ _ _ _ _ _ _ ltac:(exact (Z.lt_le_incl _ _ P)) (value_identity ka i) (value_identity ka (i+2)) L) as [A B].
 split;[exact A|]. exact (B U).
Qed.
Lemma rebate_bounds ka i c y j :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> j<=4 ->
 let z:=p4 (P0K ka) in
 (6000*z<=rebate ka i y j /\
   (4*rebate ka i y j<=p4 (baseE ka)))%Z.
Proof.
 intros K J B Y C z. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (sent_band ka i c K ltac:(lia) B) as S0.
 destruct (jump_amount ka i K J) as (D & F).
 pose proof (offset_upper ka (i+2) j K ltac:(lia) C) as U.
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (high_value ka i K ltac:(lia)) as V. rewrite fourS in V.
 assert (A:startCost ka=(64*p4 (P0K ka))%Z).
 { unfold startCost,PbK. rewrite !base_scale,fourS. ring. }
 pose proof (four_pos (S (baseE ka))).
 pose proof (shift_gap ka (i+2) j y K ltac:(lia) C ltac:(lia)) as G.
 pose proof (offh3 (baseE ka) 0 ltac:(lia)) as O. cbn [Z.of_nat] in O.
 pose proof (cw0_le (baseE ka-1) ltac:(unfold baseE;lia)).
 assert (X:p4 (baseE ka)=(64*z*z)%Z).
 { replace (baseE ka) with (3+(P0K ka+P0K ka)) by (unfold baseE;lia).
   rewrite !lin3e214_end.p4plus. change (p4 3) with 64%Z. unfold z. ring. }
 unfold offsetE in U. unfold rebate,bk.
 assert (M:(Z.of_nat (baseE ka)<=z)%Z) by (unfold baseE,z;lia).
 unfold z in *. split;[lia|].
 lia.
Qed.
End lin3e483_gap.

Module lin3e364_offset.
Import lin3k_phi lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap lin3e196_born lin3e205_collision lin3e205_fall lin3e205_pair lin3e208_gaps lin3e89_arr
 lin3e197_turn lin3e213_train lin3e360_pair lin3e360_gap lin3e205_turn lin3e364_cost lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma offset_exact ka i c :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 let p:=P0K ka in
 offsetE ka i c= -strength ka i-14-2*p4 (S p)-8*Z.of_nat (Lp (p-1)).
Proof.
 intros H J F p. assert (C:(c<=4)%nat) by (rewrite (initial_charge _ _ H F);lia).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (B:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train _ _ _ _ H J C B) as G.
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) (proj1 B))) as L.
 pose proof (four_pos (S (P0K ka))).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (proj1 (old_word p ltac:(unfold p;lia))) as D.
 unfold p in D. rewrite kap_kapG,(kap3_P0K ka H) in D.
 unfold offsetE. fold u. unfold gap4,lin3e205_fall.spent,gdead,g3,lin3e205_turn.slack in G,L |- *.
 rewrite (initial_cost ka i H) in G,L |- *. rewrite (initial_charge _ _ H F) in G |- *.
 unfold p,pZ in *. lia.
Qed.
End lin3e364_offset.

Module lin3e484_cash.
Import List lin3e21_res lin3e35_kap lin3e36_res lin3b1_jump lin3e35_hcr lin3e196_born lin3e213_train lin3e356_width lin3e205_arrival lin3e360_gap
 lin3e360_pair lin3e136_gap lin3e360_lower lin3e364_offset lin3e89_arr lin3e484_width lin3e89_e83 lin3e364_cost lin3e89_dig lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma old_offset ka i c :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 offsetE ka i c=2-room_at ka i.
Proof.
 intros K J B. pose proof (offset_exact ka i c K J B) as O. cbv zeta in O.
 rewrite (signal ka i K),fourS in O.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (p4_Lp (P0K ka-1)) as A. replace (S (P0K ka-1)) with (P0K ka) in A by lia.
 pose proof (p4_Lp (P0K ka)) as D. rewrite fourS in D.
 unfold room_at. rewrite LpN_eq. lia.
Qed.
Lemma old_bill ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 15*(arriveV ka i+p4 (S (baseE ka))+6*pZ ka+14)=fee15 ka i.
Proof.
 intros K J. pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (F:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact K. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 unfold fee15. rewrite F. rewrite (pre_value ka i K J) in V. fold (price_at ka i) in V.
 ring_simplify in V. ring_simplify. lia.
Qed.
Lemma old_backoff ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 15*(arriveV ka i+bk (baseE ka) 0-4)=fee15 ka i.
Proof.
 intros K J. rewrite <-(old_bill ka i K J). unfold bk.
 pose proof (offh3 (baseE ka) 0 ltac:(lia)) as A. cbn [Z.of_nat] in A.
 replace (baseE ka-1)%nat with (PK ka) by (unfold baseE,PK;lia).
 rewrite (proj2 (old_word (PK ka) ltac:(unfold PK;lia))), (kap_K ka K).
 unfold pZ. assert (showE:Z.of_nat (baseE ka)=2*Z.of_nat (P0K ka)+3) by (unfold baseE;lia).
 assert (R:Z.of_nat (PK ka)=2*Z.of_nat (P0K ka)+2) by (unfold PK;lia). lia.
Qed.
Theorem sent_identity ka i c :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 15*sentE ka i c=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J B.
 destruct (all_indices ka i K) as (A & N & _).
 pose proof (old_bill ka i K ltac:(lia)) as V.
 pose proof (gk_GK ka K i 1) as M. cbn [gk] in M. rewrite Nat.add_1_r in M.
 apply (f_equal Z.of_N) in M. rewrite N2Z.inj_add,N2Z.inj_mul in M.
 change (Z.of_N 16) with 16 in M.
 assert (F: fZ ka=4*(3*Z.of_N (LpN (P0K ka))+1)).
 { unfold fZ,wZ. rewrite <-(WWZ ka K),pow4_L. reflexivity. }
 unfold sentE,pair_width. rewrite (old_offset ka i c K J B),Nat2Z.inj_add,
   (generated_width ka i K ltac:(lia)),(generated_width ka (S i) K ltac:(lia)).
 unfold room_at,eXK,dE,pK,dZK in *.
 assert (R:Z.of_nat (baseE ka)=2*pZ ka+3) by (unfold baseE,pZ;lia). unfold pZ in *. lia.
Qed.
End lin3e484_cash.

Module lin3e484_tag.
Import List lin3e35_kap lin3e36_res lin3e196_born lin3e216_room lin3e354_birth lin3e360_gap lin3e360_pair lin3e89_climb lin3e483_gap lin3e483_uniform
 lin3e89_e83 lin3e364_cost lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_unit lin3e484_cash lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_source ka i :
 (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*early_amount ka i=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J. assert (P:(1<=P0K ka)%nat) by (unfold P0K;lia).
 destruct (born (P0K ka) P) as (c & C & _).
 unfold early_amount. rewrite <-(birth_round _ _ P C). exact (sent_identity ka i c K J C).
Qed.
Theorem absolute_rem ka i r :
 (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*r=15*(early_amount ka i-2-room_at ka (i+2))-fee15 ka (i+2) ->
 KR (PK ka)+6-3*r=tokJ ka (i+2) 2 /\ r=remT ka (i+2) 2.
Proof.
 intros K J A. pose proof (early_source ka i K J) as E.
 destruct (all_indices ka (i+2) K) as (S1 & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as M.
 replace (S (S i)) with (i+2)%nat in M by lia.
 assert (F:KR (PK ka)+6-3*r=tokJ ka (i+2) 2) by (rewrite KR_val by exact K;lia).
 split;[exact F|]. unfold remT. lia.
Qed.
Theorem retreat_rem ka i c y j :
 (3<=ka)%nat -> (i+3<=i0K ka)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat y=sentE ka i c ->
 p4 (S (baseE ka))<=Z.of_nat y -> birth_cost (P0K ka) j ->
 rebate ka i y j=remT ka (i+2) 2 /\
 KR (PK ka)+6-3*rebate ka i y j=tokJ ka (i+2) 2.
Proof.
 intros K J C Y L B.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 pose proof (initial_charge ka _ K B).
 pose proof (shift_gap ka (i+2) j y K ltac:(lia) ltac:(lia) A) as D.
 pose proof (old_offset ka (i+2) j K ltac:(lia) B) as U. unfold offsetE in U.
 pose proof (old_backoff ka (i+2) K ltac:(lia)) as V.
 assert (T:Z.of_nat y=early_amount ka i).
 { unfold early_amount. rewrite <- (birth_round (P0K ka) c ltac:(unfold P0K;lia) C). exact Y. }
 apply and_comm. apply absolute_rem;[exact K|lia|]. unfold rebate. lia.
Qed.
End lin3e484_tag.

Module lin3e484_both.
Import List lin3e35_kap lin3e36_res lin3e196_born lin3e36_resK lin3e213_train lin3e354_birth lin3e208_value lin3e360_gap lin3e360_limit lin3e483_uniform
 lin3e89_e83 lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_unit lin3e9_inv lin3e484_tag lin3e480_prices lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition amount ka i := (sArr45 ka i+nArr15 ka i+90)/15.
Lemma aligned_amount ka a nn : (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 amount ka (i0K ka+a)=tok1 ka (i0K ka+a).
Proof.
 intros K F A. pose proof (tok1_45 ka nn K F a A).
 destruct (arr_e83 ka a K) as (X & Y & _). unfold amount. lia.
Qed.
Lemma pre_amount ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 amount ka i=early_amount ka i /\ p4 (S (baseE ka))<=amount ka i.
Proof.
 intros K J. pose proof (early_source ka i K J).
 assert (P:(1<=P0K ka)%nat) by (unfold P0K;lia).
 destruct (born (P0K ka) P) as (c & B & _).
 pose proof (sent_band ka i c K J B) as A.
 rewrite (birth_round _ _ P B) in A. fold (early_amount ka i) in A.
 pose proof (high_value ka i K J). pose proof (four_pos (S (P0K ka))). unfold amount. lia.
Qed.
Lemma rem_amount ka i : (4<=ka)%nat -> (2<=i<=12*ka)%nat ->
 KR (PK ka)+6-3*remT ka i 2=tokJ ka i 2 /\ RangeZ (PK ka) (remT ka i 2).
Proof.
 intros K I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i 2) by (unfold expOK;lia).
 pose proof (tok_div3 ka H i 2 ltac:(lia) E).
 split;[lia|]. apply (rem_range ka H _ (tokJ ka i 2));[lia| |].
 - exact (proj1 (linear_price ka i 2 K ltac:(lia) ltac:(lia) E)).
 - exact (tok_ub ka H i 2 ltac:(lia) E).
Qed.
End lin3e484_both.

Module lin3e483_back.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e196_born lin3c3_marker lin3e205_turn
 lin3e38_lvk lin3e197_span lin3e216_room lin3e213_train lin3e356_width lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair
 lin3e136_gap lin3e361_train lin3e361_merge lin3e483_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem retreat_wipe ka i c y :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\
 short_space (PK ka) g /\
 forall l r, wipe_to ka (i+2) y l r (cfgR (ls l [2;t]) 2 (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2))) (tc t1 *> [S0]^^g *> mk6 *> r)).
Proof.
 intros K J B Y L. pose proof (PZ ka K) as Pg.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 destruct (pair_wipe ka (i+2) y K ltac:(lia) A) as (j & X & n & Bj & C & Len & E & Path).
 pose proof (arrival_width _ _ _ _ _ _ (fun l r=>bare_rear _ _ _ l r _ (start_big ka y A) (Path l r))) as W.
 destruct (rebate_bounds _ _ _ _ _ K J B Y C) as (D & U).
 set (q:=baseE ka). set (G:=gap4 ka (i+2) y j) in *.
 set (I:=(arriveV ka (i+2)-Z.of_nat G)%Z).
 set (g:=Z.to_nat (rebate ka i y j)).
 assert (P: q=S (PK ka)) by (unfold q,baseE,PK;lia).
 assert (H:10<=PK ka) by (unfold PK;lia).
 assert (F:(6000*p4 (P0K ka)<=Z.of_nat g /\ Z.of_nat g=rebate ka i y j)%Z)
   by (unfold g;pose proof (four_pos (P0K ka));lia).
 assert (M:Rep (K1,[0],q,I) X (N.of_nat G)).
 { split;[intro R;subst X;cbn in Len;lia|]. split;[exact Len|].
   split;[reflexivity|]. unfold I,Eh. cbn [hv]. lia. }
 assert (V:(12*Z.of_nat q<=arriveV ka (i+2))%Z).
 { pose proof (high_value ka (i+2) K ltac:(lia)) as T.
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as S0.
   rewrite <-p4_eq in S0. unfold q,baseE. lia. }
 assert (T:(I+bk q 0<=0)%Z).
 { unfold rebate in D. fold G q in D. unfold I. pose proof (four_pos (P0K ka)). lia. }
 assert (R:12*q<=G).
 { pose proof (offh3 q 0 ltac:(lia)). pose proof (four_pos (S q)). unfold bk,I in T. lia. }
 destruct (backoff K1 0 q I X (N.of_nat G) ltac:(discriminate) ltac:(lia) M
  ltac:(unfold I;lia) ltac:(lia) ltac:(lia)) as (_ & Step).
 destruct (Step 0inf n 0inf) as (t & _ & Price & _).
 exists j,g,t. split;[exact Bj|]. split;[exact C|]. split;[exact (proj2 F)|].
 split.
 { pose proof (shift_gap ka (i+2) j y K ltac:(lia) C A) as Eq.
   fold G in Eq. unfold sentE,offsetE. fold q. unfold I in Price.
   cbn [kT tlen tc length] in Price. lia. }
 split;[exact (proj1 F)|]. split.
 - split;[exact H|]. split;[pose proof (four_pos (P0K ka));lia|].
   rewrite (proj2 F),<-P. exact U.
 - intros l r Kt W0 r0 A1 B1 C1. eapply progress_evstep_trans;[exact (Path l r Kt W0 r0 A1 B1 C1)|].
   destruct (Step l n (mk6 *> r)) as (t' & Run & Zt & _).
   replace t' with t in Run by lia. rewrite Nat2N.id in Run.
   assert (Eq:Z.to_nat (- (I + Z.of_nat 0 * p4 (S q) + bk q 0))=g).
   { unfold g,rebate,I. fold G q. f_equal. ring. }
   rewrite Eq in Run.
   replace (q-1) with (PK ka) in Run by lia.
   unfold arrival4. fold G.
   destruct (W0_facts (PK ka) ltac:(lia)) as (_ & _ & _ & E0 & _).
   rewrite E0. exact Run.
Qed.
Theorem retreat ka i c y :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\
 short_space (PK ka) g /\
 forall l b r, input ka (i+2) y l (lin3e197_span.behind (baseE ka) b r) -[tm]->+
 near (PK ka) g (ls l [2;t]) b r.
Proof.
 intros K J B Y L. destruct (retreat_wipe ka i c y K J B Y L) as (j & g & t & A1 & A2 & A3 & A4 & A5 & A6 & P).
 exists j,g,t. repeat (split;[assumption|]). intros l b r. unfold near. replace (S (PK ka)) with (baseE ka) by (unfold baseE,PK;lia).
 apply bare_rear;[|apply P]. pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;pose proof (PZ ka K);pose proof (lZ ka K);lia)) as Z.
 rewrite <-p4_eq in Z. unfold baseE in *. lia.
Qed.
End lin3e483_back.

Module lin3e484_pre.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e196_born lin3c3_marker lin3e205_turn lin3e213_train lin3e354_birth
 lin3e360_gap lin3e360_pair lin3e483_back lin3e483_uniform lin3e92_inv lin3e484_tag lin3e484_both lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition before_child ka i l r :=
 cfgR (ls l [2;Z.to_nat (amount ka i)]) 2
  (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2)))
  (tc t1 *> [S0]^^(Z.to_nat (remT ka i 2)) *> mk6 *> r).
Theorem pre_wipe ka i l r :
 3<=ka -> i+3<=i0K ka ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J.
 assert (P0:1<=P0K ka) by (unfold P0K;lia).
 destruct (born (P0K ka) P0) as (c & B & _).
 set (y:=Z.to_nat (amount ka i)).
 destruct (pre_amount ka i K ltac:(lia)) as (Y0 & L0).
 assert (Y:Z.of_nat y=sentE ka i c).
 { rewrite (birth_round _ _ P0 B). fold (early_amount ka i).
   unfold y. pose proof (four_pos (S (baseE ka))). lia. }
 assert (L:(p4 (S (baseE ka))<=Z.of_nat y)%Z) by lia.
 destruct (retreat_wipe ka i c y K J B Y L) as (j & g & t & Bj & _ & G & S0 & _ & _ & P).
 pose proof (proj1 (retreat_rem ka i c y j K J B Y L Bj)) as Exact.
 assert (Nt:Z.to_nat (amount ka (i+2))=t).
 { rewrite (proj1 (pre_amount ka (i+2) K ltac:(clear - J;lia))). unfold early_amount.
   rewrite <-(birth_round _ _ P0 Bj),<-S0,Nat2Z.id. reflexivity. }
 unfold before_child. rewrite Nt,<-Exact,<-G,Nat2Z.id. exact (P l r).
Qed.
End lin3e484_pre.

Module lin3e486_align.
Import List lin3t_round lin3e35_kap lin3e36_res lin3c3_marker lin3e38_lvk lin3e36_resK lin3e360_gap lin3e89_climb lin3e89_pop lin3e89_e83 lin3e89_tokj
 lin3e83_law lin3e92_inv lin3e484_tag lin3e484_both lin3e9_unit lin3s3_fdesc lin3e205_turn lin3e484_pre lin3e92_crossz lin3e115_e2 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fits_strip ka : 4<=ka -> fitsK ka (12*ka+4).
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le ka 2). unfold fitsK,i0K,PbK,pK in *. lia.
Qed.
Local Open Scope Z_scope.
Lemma amount_full ka i : (4<=ka)%nat -> (i+2<=12*ka)%nat ->
 3<=amount ka i /\ 15*amount ka i=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J. assert (H:(3<=ka)%nat) by lia.
 destruct (le_dec (S i) (i0K ka)) as [A|A].
 - destruct (pre_amount ka i H ltac:(lia)) as (E & B).
   rewrite E in *. split;[|exact (early_source ka i H ltac:(lia))].
   pose proof (PZ ka H). pose proof (lZ ka H).
   pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;lia)) as M.
   rewrite <-p4_eq in M. unfold baseE in *. lia.
 - set (a:=(i-i0K ka)%nat).
   assert (E:i=(i0K ka+a)%nat) by (unfold a;lia).
   pose proof (fits_strip ka ltac:(lia)) as F.
   rewrite E,(aligned_amount ka a _ H F ltac:(lia)).
   pose proof (tok1_ge ka _ H F a ltac:(lia)).
   pose proof (tok1_45 ka _ H F a ltac:(lia)).
   destruct (arr_e83 ka a H) as (X & Y & _). lia.
Qed.
Lemma fee_full ka i :
 (4<=ka)%nat -> (i+2<=12*ka)%nat ->
 15*remT ka (i+2) 2=15*(amount ka i-2-room_at ka (i+2))-fee15 ka (i+2).
Proof.
 intros K J. assert (H:(3<=ka)%nat) by lia.
 assert (I:(2<=i+2<=12*ka)%nat) by lia.
 pose proof (proj1 (rem_amount ka (i+2) K I)) as D.
 pose proof (proj2 (amount_full ka i K J)).
 destruct (all_indices ka (i+2) H) as (A & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as U.
 replace (S (S i)) with (i+2)%nat in U by lia. rewrite KR_val in D by exact H. lia.
Qed.
Local Open Scope nat_scope.
Theorem aligned_wipe ka i a nn l r :
 4<=ka -> i+2<=12*ka -> i+2=i0K ka+a -> fitsK ka nn -> a+2<=nn ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J Eq F A. assert (H:3<=ka) by lia.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 pose proof (fee_full ka i K J) as E.
 assert (I:2<=i+2<=12*ka) by lia.
 pose proof (proj2 (rem_amount ka (i+2) K I)) as (R & _).
 rewrite Eq in E,R |- *.
 change (15*remT ka (i0K ka+a) 2=
    15*(amount ka i-2-roomK ka a)-bA15 ka a)%Z in E.
 pose proof (proj1 (amount_full ka i K J)) as L.
 set (v:=Z.to_nat (amount ka i)).
 assert (D:(3<=v /\ Z.of_nat v=amount ka i)%nat) by (unfold v;lia).
 set (b:=bOf (S (PK ka)) s).
 set (g:=(N.to_nat b+Z.to_nat (remT ka (i0K ka+a) 2))%nat).
 assert (G:(Z.of_nat (v-2)=Z.of_nat g+roomK ka a)%Z) by (unfold g,b;lia).
 intros Ktop W0 r0 HK HW HR.
 pose proof (pop_arr ka nn a l Ktop W0 r0 (v-2) g (mk6 *> r) H F A
   HK HW HR G) as Path.
 rewrite Es,En in Path.
 replace (2*P0K ka+3) with (S (PK ka)) in Path by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Path by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) in Path by lia.
 pose proof (flevel_bOf (S (PK ka)) s (N.of_nat g) ltac:(unfold PK;lia)
    ltac:(unfold g,b;lia)) as Step.
 pose proof (proj2 (flevel_spec (S (PK ka)) t1 s (N.of_nat g) b l (N.to_nat n) (mk6 *> r)
   (or_intror eq_refl) ltac:(unfold PK;lia) W Step)) as Run.
 replace (S (PK ka)-1) with (PK ka) in Run by lia.
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold before_child. rewrite (aligned_amount ka a nn H F A),<-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat g-b)) with (Z.to_nat (remT ka (i0K ka+a) 2)) in Run
   by (unfold g;lia).
 exact Run.
Qed.
Theorem wipe_next ka i l r :
 4<=ka -> i+2<=12*ka ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J. destruct (le_dec (i+3) (i0K ka)) as [B|B].
 - exact (pre_wipe ka i l r ltac:(lia) B).
 - exact (aligned_wipe ka i (i+2-i0K ka) _ l r K J ltac:(lia)
     (fits_strip ka ltac:(lia)) ltac:(lia)).
Qed.
End lin3e486_align.

Module lin3e486_front.
Import lin3r_rules lin3e16_res lin3e78_old.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition two_in ka i l :=
 resN l [lin3e78_old.chk ka (i+2);lin3e78_old.chk ka (S (i+2))].
End lin3e486_front.

Module lin3e494_front.
Import List lin3r_rules lin3r_round lin3w_episodes lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e134_tok lin3e484_both lin3e484_pre
 lin3e13_turn lin3e212_merge lin3e486_front lin3e486_align lin3e480_prices.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition each ka i t := List.map (fun j=>Z.to_N (tokJ ka i j)) (seq 2 t).
Definition stripe ka i t := rev (Z.to_N (amount ka i)::each ka i t).
Fixpoint trail (xs:list N) G r :=
 match xs with
 | []=>[S0]^^(N.to_nat G) *> r
 | x::ys=>[S0]^^(N.to_nat (x-2)) *> mk6 *> trail ys G r
 end.
Lemma extend_list ka i t :
 each ka i (S t)=each ka i t++[Z.to_N (tokJ ka i (2+t))].
Proof. unfold each. rewrite seq_S,map_app. reflexivity. Qed.
Lemma extend_stripe ka i t :
 stripe ka i (S t)=Z.to_N (tokJ ka i (2+t))::stripe ka i t.
Proof.
 unfold stripe. rewrite extend_list. cbn [rev]. rewrite rev_app_distr. reflexivity.
Qed.
Lemma trail_join xs x G r :
 trail (xs++[x]) G r=trail xs (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r).
Proof. induction xs as [|a xs IH];[reflexivity|]. cbn [app trail]. rewrite IH. reflexivity. Qed.
Lemma trail_strip xs G r :
 trailR (List.map (fun X=>(X-2)%N) xs) (mk6 *> [S0]^^(N.to_nat G) *> r)=
 mk6 *> trail xs G r.
Proof. induction xs as [|a xs IH];[reflexivity|]. cbn [List.map trailR trail]. rewrite IH. reflexivity. Qed.
Lemma old_token ka i j : 4<=ka -> 2<=j -> 2*j+4<=i<=12*ka ->
 let x:=Z.to_N (tokJ ka i j) in (4098<=x)%N /\ Z.of_N x=tokJ ka i j.
Proof.
 intros K J I x. pose proof (proj1 (linear_price ka i j K J ltac:(lia)
   ltac:(unfold expZ;lia))).
 pose proof (capK_big ka ltac:(lia)). unfold x. lia.
Qed.
Theorem stripe_run ka i t l G r Ke W0 r0 Ys :
 4<=ka -> 2*(2+t)+4<=i+2<=12*ka ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (fw Ke W0)) r0=[S0]^^(N.to_nat G) *> r -> Forall (fun y=>(2<=y)%N) Ys ->
 lin3w_wipe.CHr (two_in ka i l) (Ke++btoks (rev Ys++stripe ka i t)) W0 r0 -[tm]->+
 before_child ka (i+2) l (trail (each ka i t++Ys) G r).
Proof.
 intros K [I J] E F B Y. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (amount_full ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs++Ys)).
 { constructor;[unfold X;lia|]. apply Forall_app. split;[|exact Y]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 replace (rev Ys++stripe ka i t) with (rev (X::xs++Ys)) by (cbn [rev];rewrite rev_app_distr,<-app_assoc;reflexivity).
 apply (wipe_next ka i l _ K J (Ke++btoks (rev (X::xs++Ys))) W0 r0
   (proj2 (Forall_app _ _ _) (conj E (btoks_ge2 _ (Forall_rev D)))) F).
 pose proof (e13_trail Ke X (xs++Ys) W0 r0 E F D) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite B in L. change ([S1]^^6) with mk6 in L. rewrite trail_strip in L. exact L.
Qed.
Theorem stripe_wipe ka i t l G r : 4<=ka -> 2*(2+t)+4<=i+2<=12*ka ->
 walkS (two_in ka i l) (stripe ka i t) (G+2) r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) G r).
Proof.
 intros K I. rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 pose proof (stripe_run ka i t l G r [] (repeat Tp (S (N.to_nat G))) r [] K I (Forall_nil _) eq_refl (rs_tl0_rep _ _) (Forall_nil _)) as R.
 rewrite app_nil_r in R. exact R.
Qed.
End lin3e494_front.

Module lin3e362_count.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e361_train lin3e361_end lin3e361_merge lin3e361_zero
 lin3e213_contact lin3r13_psi lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition independent q g :=
 Z.of_nat (trainBill q g)+valueE q g+bias [] (sizeE q) tE.
Lemma counter_exact q g b : short_space q g ->
 Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g ->
 Z.of_nat (countE q g b)=independent q g /\
 29*p4 (tailSize q)<=independent q g.
Proof.
 intros F B. pose proof (four_pos (S q)). set (z:=p4 (S q)).
 pose proof (proj2 (train_end q g (Z.to_N z) F ltac:(unfold z;lia))) as U.
 pose proof (lin3e38_lvk.p4_lin (tailSize q) ltac:(destruct F;unfold tailSize;lia)) as T.
 rewrite <-p4_eq in T.
 assert (K:29*p4 (tailSize q)<=independent q g).
 { unfold independent,lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. unfold sizeE,tailSize in *. lia. }
 split;[|exact K]. pose proof (four_pos (tailSize q)).
 unfold countE,independent in *. unfold lin3e213_contact.base,psi in B. lia.
Qed.
End lin3e362_count.

Module lin3e364_value.
Import lin3t_round lin3b1_jump lin3r20_round lin3e82_word lin3e136_gap lin3e190_merge lin3e208_marker lin3e213_train lin3e214_end lin3e9_inv
 lin3e361_train lin3e361_end lin3e361_merge lin3e362_count lin3e364_cost lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_ledger q g : (1<=q)%nat -> kap q=(N.of_nat q+2)%N ->
 let x:=p4 q in let z:=shift0 (headI q g) in
 15*independent q g=15*Z.of_nat g+45*Z.of_nat q+109+
  x*(160-1920*(z+2)+4096*x+7680*x).
Proof.
 intros H K x z. destruct (old_word q H) as (_ & W). rewrite K in W.
 pose proof (mass_formula (S q)) as M. unfold trainMass in M.
 pose proof (trv_formula (S q) z) as V. unfold z in V. fold (tailI q g) in V.
 rewrite fourS in V,M. fold x in V,M.
 assert (T:p4 (tailSize q)=4*x*x) by (unfold tailSize;rewrite p4plus,fourS;unfold x;ring).
 unfold independent,valueE,trainBill. rewrite T,cl_P by (discriminate||reflexivity).
 unfold lin3e190_merge.bias,lin3e190_merge.normal,sizeE,tailSize.
 cbn [baseF hc kT tlen tc length]. destruct (W0_facts q H) as (_ & L & _).
 unfold z. ring_simplify in V. ring_simplify. lia.
Qed.
End lin3e364_value.

Module lin3e485_same.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e354_birth lin3e360_head lin3e89_climb lin3e89_pop lin3e483_uniform lin3e92_inv lin3e480_early
 lin3e484_both lin3e362_count.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition gap_at_six ka := Z.to_nat (remT ka 6 2).
Definition start_count ka := independent (PK ka) (gap_at_six ka).
Lemma regular_gap ka a c :
 4<=ka -> i0K ka+a=6 -> birth_cost (P0K ka) c ->
 creditA ka 4 a c=remT ka 6 2.
Proof.
 intros K E C. pose proof (proj1 (fits_open ka K)) as J.
 pose proof (lin3e486_align.fee_full ka 4 K ltac:(lia)) as L.
 replace (4+2) with (i0K ka+a) in L by lia.
 change (15*remT ka (i0K ka+a) 2=15*(amount ka 4-2-roomK ka a)-bA15 ka a)%Z in L.
 rewrite (proj1 (pre_amount ka 4 ltac:(lia) J)) in L.
 unfold early_amount in L. rewrite <-(birth_round (P0K ka) c ltac:(unfold P0K;lia) C) in L.
 unfold creditA. rewrite <-E. lia.
Qed.
End lin3e485_same.

Module lin3e485_clock.
Import lin3e35_kap lin3e9_unit lin3b1_jump lin3e92_inv lin3e485_same.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition charge_at ka i :=
 (KR (PK ka)-4*remT ka i 2+
   (8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4))%Z.
Definition reserve10 ka := Z.to_nat (start_count ka-1-charge_at ka 8).
End lin3e485_clock.

Module lin3e496_extra.
Import List lin3r_rules lin3r_round lin3c3_marker lin3e484_pre lin3e13_turn lin3e212_merge lin3e486_front lin3e494_front.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem extra_wipe ka i t l G r Y : 4<=ka -> 2*(2+t)+5<=i+2<=12*ka -> (2<=Y)%N ->
 walkS (two_in ka i l) (Y::stripe ka i t) (G+2) r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) (Y-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r)).
Proof.
 intros K I B. rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 pose proof (stripe_run ka i t l G r [] (repeat Tp (S (N.to_nat G))) r [Y] K ltac:(lia) (Forall_nil _) eq_refl (rs_tl0_rep _ _) ltac:(repeat constructor;exact B)) as R.
 rewrite trail_join in R. exact R.
Qed.
End lin3e496_extra.
