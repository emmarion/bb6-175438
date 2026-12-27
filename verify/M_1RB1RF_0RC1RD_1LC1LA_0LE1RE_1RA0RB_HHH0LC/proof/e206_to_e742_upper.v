(* 10 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d26_to_e65_const e101_to_e121_lev e105_to_e107_skel
 e105_to_e608_balance e12_to_e17_bval e131_to_e197_turn e196_to_e205_collision e197_bounds_to_dash e197_to_e213_contact e208_to_e356_parent
 e208_to_e371_end e22_to_e55_even e25_to_e74_c0 e36_to_e78_old e395_to_e761_measure e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_to_e74_stk
 e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e82_to_e456_cap e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e206_toll.
Import lin3d27_death lin3e35_kap lin3e96_ind lin3e17_any lin3e136_gap lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span
 lin3e91_chain lin3e197_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition credit m :=
 let p := P0K (S (S m)+2) in
 thrD m + 3*p4 (S (wide p)).
Lemma toll_ceiling p G : permit p G -> toll p G <= 3*p4 (S (wide p)).
Proof.
 intro T. destruct (child_path p G T) as (X & n & (L & E & _) & _).
 pose proof (Ew_ub X) as A. rewrite E,L,<-p4_eq in A.
 pose proof (first_scale (wide p) ltac:(unfold wide;lia)) as B.
 unfold gap1 in B. unfold toll. lia.
Qed.
Lemma credit_pay m a gd c :
 (c<=4)%nat -> credit m <= Z.of_N a ->
 let ka:=(S (S m)+2)%nat in let p:=P0K ka in
 Z.of_nat gd = gfar (S m) (Fb0of m a) - 4 - lin3d25_comp.Uout p - Kd p ->
 toll p (left_gap ka 0 c)<=Z.of_nat gd.
Proof.
 intros C A ka p D.
 pose proof (enabled ka 0 c ltac:(unfold ka;lia) ltac:(lia) C) as M.
 pose proof (toll_ceiling _ _ M) as B.
 pose proof (range0 m) as K. cbv zeta in K.
 unfold credit in A. fold ka p in A,K,B.
 pose proof (p4_Lp (wide p)).
 pose proof (regular_gap m a ltac:(lia)) as V. cbv zeta in V. fold ka p in V. lia.
Qed.
End lin3e206_toll.

Module lin3e328_base.
Import lin3r_rules lin3r_round lin3w_wipe lin3d26_debris lin3d27_death lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e96_ind lin3e137_cnt lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3c9_glue lin3e197_span.
Local Open Scope nat_scope.
Lemma stack_base m Fb irr gd R :
 DthAt m Fb irr gd R =
 lin3w_wipe.CHr (resN (Lres m Fb) (List.map (lin3e78_old.chk (S m + 2)) (seq (if irr then 1 else 0) (cntA m irr))))
   (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S m + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Proof.
 unfold DthAt,cntA,Lres. destruct (Nat.even m);reflexivity.
Qed.
Theorem pair_base m b irr gd R :
  DthAt m b irr gd R -[tm]->+ pairAt m irr (Lres m b) gd R.
Proof.
  rewrite (stack_base m b irr gd R). set (L:=Lres m b).
  unfold pairAt. cbv zeta.
  assert (H : 2 <= cntA m irr).
  { pose proof (kL_ge m). unfold cntA. destruct (Nat.even m), irr; lia. }
  destruct (cntA m irr) as [|[|n]]; try lia. replace (S (S n) - 2) with n by lia.
  cbn [seq List.map].
  exact (proj1 (two_chunks (S m + 2) (if irr then 1 else 0)
    (resN L (List.map (lin3e78_old.chk (S m + 2)) (seq (S (S (if irr then 1 else 0))) n)))
    _ ltac:(lia) ltac:(unfold i0K; destruct irr; lia))).
Qed.
Theorem child_base m (irr:bool) :
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  exists X n h b K c, opening_data ka i X n h b K c /\
    forall Fb gd R, DthAt m Fb irr gd R -[tm]->+ opened m irr (Lres m Fb) gd R n h b K c.
Proof.
  intros ka i. assert (A : 3 <= ka) by (unfold ka; lia).
  assert (I : S i <= i0K ka) by (unfold i,i0K; destruct irr; lia).
  destruct (reaches_contact ka i A I) as (X & n & h & T & _ & W).
  destruct (spawn ka i X n h A I T) as (b & K & c & U & B & J & H & R1).
  exists X,n,h,b,K,c. split.
  - exact (conj T (conj U (conj B (conj J H)))).
  - intros Fb gd R. pose proof (pair_base m Fb irr gd R) as P.
    eapply progress_trans; [exact P|].
    eapply evstep_progress_trans; [apply W|apply R1].
Qed.
Theorem exit_base m (irr:bool) :
 let ka := S m + 2 in let i := if irr then 1 else 0 in
 exists X n h b K c x Z j, opening_result ka i X n h b K c x Z j /\
   forall Fb gd R, DthAt m Fb irr gd R -[tm]->+ leave m irr (Lres m Fb) gd R n h b K x Z j.
Proof.
  intros ka i. destruct (child_base m irr) as (X & n & h & b & K & c & D & T).
  assert (H : 3<=ka) by (unfold ka;lia).
  assert (I : i<=i0K ka) by (unfold i,i0K;destruct irr;lia).
  pose proof (enabled ka i c H I (proj1 (proj2 (proj2 D)))) as A.
  destruct (child_path _ _ A) as (Z & j & E & B).
  destruct (B 0inf 0inf) as (x & F & _).
  exists X,n,h,b,K,c. exists x,Z,j. split; [exact (conj D (conj F E))|].
  intros Fb gd R. pose proof (T Fb gd R) as S0r. set (L:=Lres m Fb) in *.
  set (l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2)))).
  destruct (B (ls l (c7toks (keyE h) b ++ K ++ [0;3+n])) ([S0]^^gd *> R)) as (y & J & R2).
  assert (x=y) by (unfold drop_spec in *;lia). subst y.
  eapply progress_trans; [exact S0r|exact R2].
Qed.
End lin3e328_base.

Module lin3e358_death.
Import lin3r_rules lin3e35_kap lin3e96_ind lin3e136_gap lin3e197_bounds lin3e197_span lin3e91_chain lin3e197_guard lin3e91_sweep lin3e206_toll.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem reserve_death m P c :
 swForm (SwO P 1 c) -> credit m<=Z.of_N (aO 1 c) ->
 exists gd, swCfg m (SwO P 1 c) -[tm]->+
   DthAt (S m) (Fb1R (S m)) false gd (farS (FarO P)) /\
   Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) /\
   forall k, (k<=4)%nat -> let ka:=(S (S m)+2)%nat in
   toll (P0K ka) (left_gap ka 0 k)<=Z.of_nat gd.
Proof.
 intros (A & B & C) D.
 pose proof (sweepO_pinch m P 1 c A B C) as T.
 assert (J:thrD m<=Z.of_N (aO 1 c)).
 { unfold credit in D. rewrite p4_Lp in D. lia. }
 destruct (Fin_farS (FarO P) A) as (X & HX & EX).
 destruct (Nat.even m) eqn:Em.
 - destruct (pinch_death_e m _ 0 X J HX Em) as (gd & Eg & R).
   rewrite <- EX in R. rewrite <- (DthAt_Er (S m) _ gd (farS (FarO P)) (evS_f m Em)) in R.
   exists gd. split;[eapply progress_trans;[exact T|exact R]|].
   split;[exact (eq_trans Eg (regular_gap m _ J))|].
   intros k K. exact (credit_pay _ _ _ _ K D Eg).
 - assert (Ho:Nat.odd m=true) by (unfold Nat.odd;now rewrite Em).
   destruct (pinch_death_o m _ 0 X J HX Ho) as (gd & Eg & R).
   rewrite <- EX in R. rewrite <- (DthAt_Or (S m) _ gd (farS (FarO P)) (evS_t m Em)) in R.
   exists gd. split;[eapply progress_trans;[exact T|exact R]|].
   split;[exact (eq_trans Eg (regular_gap m _ J))|].
   intros k K. exact (credit_pay _ _ _ _ K D Eg).
Qed.
End lin3e358_death.

Module lin3e358_entry.
Import lin3r_rules lin3e35_kap lin3e96_ind lin3e197_bounds lin3e197_span lin3e91_chain lin3e197_guard lin3e91_sweep lin3e206_toll lin3e358_death
 lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition room_after m gd d :=
 let ka:=(S (S m)+2)%nat in let p:=P0K ka in
 forall k, (k<=4)%nat -> toll p (left_gap ka 0 k)+d<=Z.of_nat gd.
Lemma keep_room m c gd d :
 credit m+d<=Z.of_N (aO 1 c) ->
 Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) ->
 room_after m gd d.
Proof.
 intros A G k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
 pose proof (toll_ceiling _ _ (enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T.
 pose proof (proj1 (range0 m)) as E. unfold credit in A. fold ka p in A. fold p in T. change (0<=minGap m) in E. lia.
Qed.
Theorem enter_regular m P c d :
 0<=d -> swForm (SwO P 1 c) -> credit m+d<=Z.of_N (aO 1 c) ->
 exists gd, swCfg m (SwO P 1 c) -[tm]->+
   DthAt (S m) (Fb1R (S m)) false gd (farS (FarO P)) /\
   Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) /\ room_after m gd d.
Proof.
 intros H F A.
 destruct (reserve_death m P c F ltac:(lia)) as (gd & R & G & _).
 exists gd. exact (conj R (conj G (keep_room m c gd d A G))).
Qed.
Definition six_entry gd :=
 DthAt 3 (Fb1R 3) false gd (farS (FarO (N.to_nat 16411559))).
Lemma nonnegative_scale k : 0<=3*p4 k.
Proof. pose proof (four_pos k). lia. Qed.
End lin3e358_entry.

Module lin3e472_cost.
Import List lin3b1_jump lin3e16_child lin3e56_memo lin3e70_step lin3e72_run lin3e72_ind lin3e84_seq lin3e76_stop lin3e106_ev lin3e106_link lin3e69_lci
 lin3e72_join lin3e196_num lin3e65_const lin3e456_land lin3e206_toll lin3e197_dash lin3e91_chain lin3e22_chk lin3e35_kap lin3e123_chk lin3e93_sweep.
Local Open Scope Z_scope.
Lemma upper_tA m : Nat.odd m=true ->
 3*tAS m<=5*scale m^2.
Proof.
  intro Ho. set (b:=0%N). assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB:4*scale m^2+100*scale m<=3*tAzE (seqL m)<=5*scale m^2-100*scale m).
  { eapply sector;[exact A|exact P|exact L|(clear - FQ Q0 Z0 Z1;lia)|exact Z0|exact Z1| | |exact ET];(clear - ET FQ M P Q0 V V1 Z0 Z1;lia). }
  rewrite (tAS_oddm m E).
  assert (0<scale m) by (unfold scale,lin3e16_child.FF;apply Z.pow_pos_nonneg;lia).
  lia.
Qed.
Lemma upper_ek p x : EvEK p x<=7936*16^Z.of_nat p.
Proof.
 unfold EvEK.
 match goal with |- context [Z.of_N ?a] =>
  assert (0<=480*4^Z.of_nat p*Z.of_N a) by
   (repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia) end.
 pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)). lia.
Qed.
Definition ceiling m :=
 let p:=lp (seqL m) in let q:=lp (seqL (S m)) in let t:=P0K (S (S m)+2) in
 5*(4^(2*Z.of_nat p+6))^2+16*4^Z.of_nat q+178*aL (S (S m))+53+
 20*4^Z.of_nat t+7936*16^Z.of_nat q+6*Z.of_nat q+20+
 3*4^(2*Z.of_nat t+2).
Lemma lbound p : Z.of_N (LpN p)<=2*4^Z.of_nat p.
Proof.
 pose proof (lin3e123_chk.LpF_Z p) as E. rewrite lin3e0_fastphi.LpF_eq in E.
 pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). lia.
Qed.
End lin3e472_cost.

Module lin3e480_parent.
Import lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e197_bounds lin3e197_dash lin3e197_span lin3e91_chain lin3e204_end
 lin3e356_parent lin3e328_base lin3e358_parent lin3e358_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem parent_here n0 gd R d :
 (0<=d)%Z -> room_after n0 gd d ->
 regular_window (S n0) (Fb1R (S n0)) R d (DthAt (S n0) (Fb1R (S n0)) false gd R).
Proof.
 intros D Room. unfold room_after in Room. cbv zeta in Room. set (m:=S n0) in *. set (Fb:=Fb1R m).
 set (ka:=S m+2) in *. set (p:=P0K ka) in *.
 destruct (exit_base m false) as (X & n & h & b & K & c & x & Z & j & O & Run).
 pose proof O as ((_ & Birth & C & _ & F) & Drop & Spec).
 assert (A:3<=ka) by (unfold ka;lia).
 assert (I:S 0<=i0K ka) by (unfold i0K;lia).
 pose proof (enabled ka 0 c A ltac:(lia) C) as P.
 set (l:=resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2)))).
 specialize (Room c C).
 destruct (parent_return p (left_gap ka 0 c) Z j gd x _ (3+n) l R P Spec Drop F
  ltac:(clear - D Room;lia)) as (y & Y & Path).
 pose proof (wide_floor _ _ P) as U. fold p in U.
 assert (Far:far_enough ka y).
 { pose proof (PZ ka A). pose proof (lZ ka A). apply far_large with (wide p).
   - unfold p,wide,PbK. lia.
   - unfold top_exit in Y. clear - U Y. unfold wide in *. lia. }
 set (g:=Z.to_nat (Z.of_nat gd-toll p (left_gap ka 0 c))).
 destruct (parent_sum ka 0 X n h b K c x Z j y A I O Far l (lin3e197_span.behind (wide p) g R))
   as (u & B & Lo & Mod & Back).
 exists c,x,y,u,g. split;[exact Birth|]. split;[exact C|]. split;[exact Drop|].
 split;[exact Y|]. split;[exact (conj Lo B)|]. split;[exact Mod|].
 split;[unfold g;clear - D Room;lia|].
 eapply progress_trans;[exact (Run Fb gd R)|].
 eapply progress_evstep_trans;[|exact Back].
 unfold leave. cbv zeta. rewrite app_assoc. exact Path.
Qed.
End lin3e480_parent.

Module lin3e404_tail.
Import List String lin3e395_band lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e96_ind.Lres lin3e96_ind.nnL lin3e94_trunc.TrS.
Definition sweep_value m fb P total :=
 (initial_width m fb+total+p4 (S P)-4*Z.of_nat P-1)%Z.
End lin3e404_tail.

Module lin3e404_entry.
Import lin3e91_chain lin3e197_guard lin3e395_band lin3e404_tail lin3e105_skel.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition gap_value m fb P total :=
 minGap m + (sweep_value m fb P total - thrD m).
Lemma gap_residue m fb P total :
 gap_value m fb P total mod 4 =
 (minGap m+initial_width m fb+total-1-thrD m) mod 4.
Proof.
 unfold gap_value,sweep_value. rewrite p4S'. lia.
Qed.
Local Opaque lin3e93_sweep.p4 minGap thrD.
End lin3e404_entry.

Module lin3e742_even.
Import List lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e72_ind lin3e69_stop lin3e69_size lin3e65_child lin3e84_seq lin3e69_lci
 lin3e72_join lin3e196_num lin3e65_const lin3e69_step.
Local Open Scope Z_scope.
Lemma top_bound F a p L Q G Sv H :
 F=4096*Q -> 2208*a+577<=Q -> 1<=a -> p=46*a+12 ->
 16*p<=L -> 3*L+1<=Q -> G<=24*L -> Sv<=4370*Q -> H<=8*L ->
 3*((22*F^2-120*(2*p+4+3)*(F+1)-127-30*F*(80*a+28-8*p-30)-15*(4-4)
  + 5*(3*(p+2+G+H+12*p+51)+3*(Sv-80*a-22-4)+2*F+24*p+103))/15+6)<=5*F^2.
Proof.
 intros. assert (Y:30*F*(80*a+28-8*p-30)>=-F^2) by (clear - H0 H1 H2 H3 H4 H5;nia).
 assert (U:120*(2*p+4+3)*(F+1)>=0) by nia.
 assert (F^2>=500000*F) by nia. lia.
Qed.
Lemma upper_even m : Nat.even m=true -> 3*tAS m<=5*scale m^2.
Proof.
 intro O. destruct (memo_seq_closed m) as (_ & HN & HL & _).
 assert (M:(1<=S m)%nat) by lia.
 pose proof (lev_pa (S m) (seqL m) M HN HL) as Pa.
 pose proof (lev_am _ _ M HN HL) as Am.
 pose proof (lev_Lp _ _ M HN HL) as Lp.
 destruct (Q_bd _ _ M HN HL) as (Q1 & Q2 & _).
 pose proof (proj2 (Sv_bd _ _ M HN HL)) as Sv.
 pose proof (proj1 (lin3e69_step.F_Q _ _ M HN HL)) as F.
 pose proof (proj2 (G_val _ _ M HN HL)) as G.
 pose proof (proj1 (z_closed _ _ M HN HL (kOf (seqL m)))) as Z0.
 assert (A:0<=16^Z.of_nat (kOf (seqL m))) by (apply Z.pow_nonneg;lia).
 assert (B:- (3312+5760*aL (S m))*16^Z.of_nat (kOf (seqL m))<=0) by nia.
 unfold tAS. rewrite O. unfold tAz,N15f,UcR,scale.
 rewrite (Yg_val _ _ M HN HL),(proj1 (Fb2_val _ _ M HN HL)),(proj2 (EvF_lv _ _ M HN HL)).
 replace (Z.of_nat (2*lp (seqL m)+4)) with (2*Z.of_nat (lp (seqL m))+4) by lia.
 pose proof (qKv_k (lp (seqL m)) ltac:(lia)) as Q.
 rewrite (absQ_k (lp (seqL m)) ltac:(clear - Pa;lia)).
 eapply top_bound;[exact F|exact Q2|lia|exact Pa|exact Lp|exact Q1|lia|exact Sv|lia].
Qed.
End lin3e742_even.

Module lin3e742_upper.
Import List lin3e16_child lin3e56_memo lin3e72_ind lin3e84_seq lin3e69_lci lin3e196_num lin3e206_toll lin3e197_dash lin3e91_chain lin3e35_kap
 lin3e93_sweep lin3e472_cost lin3e742_even.
Local Open Scope Z_scope.
Lemma both_tA m : 3*tAS m<=5*scale m^2.
Proof.
 destruct (Nat.even m) eqn:E;[exact (upper_even m E)|].
 apply upper_tA. unfold Nat.odd. now rewrite E.
Qed.
Lemma all_credit m : credit m<=ceiling m.
Proof.
 pose proof (both_tA m) as A.
 pose proof (upper_ek (lp (seqL (S m))) (lin3e23_end.x0N (S (S m)+2))).
 pose proof (lbound (lp (seqL (S m)))). pose proof (lbound (P0K (S (S m)+2))).
 unfold credit,ceiling,thrD,cFS,LN_,wide. rewrite roomNeed_eq,p4_eq.
 unfold scale,lin3e16_child.FF in A.
 replace (Z.of_nat (2*lp (seqL m)+4+2)) with (2*Z.of_nat (lp (seqL m))+6) in A by lia.
 replace (Z.of_nat (S (2*P0K (S (S m)+2)+1))) with (2*Z.of_nat (P0K (S (S m)+2))+2) by lia.
 pose proof (Z.pow_nonneg (4^(2*Z.of_nat (lp (seqL m))+6)) 2
   (Z.pow_nonneg 4 _ ltac:(lia))). lia.
Qed.
End lin3e742_upper.
