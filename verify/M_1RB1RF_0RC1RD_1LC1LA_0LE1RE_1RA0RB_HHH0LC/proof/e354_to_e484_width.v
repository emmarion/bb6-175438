(* 8 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 e106_to_e194_cut e12_to_e17_bval e17_to_e19_step e196_balance_to_balance e196_to_e205_collision e197_to_e213_contact e19_chain_to_chain
 e19_to_e21_chk e21_to_e36_cells e26_to_e485_digits e36_to_e78_old e74_to_e196_spill e89_arr_to_arr e93_to_e612_life s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e354_saved.
Import lin3k_phi lin3d31_child lin3e17_any lin3e196_short lin3e15_psi lin3s7_blk lin3c9_glue lin3s_frame lin3e204_digits.
Theorem saved_cells q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (lin3k_phi.enc (dg X++[0]))=Some (2::b::K) ->
 exists W, length W=S q /\ Ew W=(4*V+4)%Z /\
    (cellsW W=cellsW X+N.of_nat h)%N /\
    c7toks (keyE h) b ++ K = lin3k_phi.stk (1::dg W).
Proof.
 intros (_ & L & P & D & _ & H) U T.
 destruct (rndc (2<=?h) X) as [[Y o] e] eqn:R.
 pose proof (digits _ _ _ _ _ _ _ _ _ P T R) as J.
 destruct (rndc_law _ _ _ _ _ P R) as (M & _ & A & _ & Cells).
 pose proof (Ew_ub Y) as N. rewrite M in N.
 assert (o=false) by (destruct o,(2<=?h);cbn [b2z] in A;try reflexivity;lia).
 subst o. exists (Y++[lastP h]). split;[rewrite length_app; cbn [length];lia|].
 split.
 - rewrite Ew_app. destruct h as [|[|[|[|h]]]];try lia;
   cbn [length Ew lastP edg Nat.leb b2z] in A |- *;
   change (4^Z.of_nat 1)%Z with 4%Z;lia.
 - split.
   + rewrite cellsW_app'.
     assert (Size:(b2n (2<=?h)%nat+cellsW [lastP h]=N.of_nat h)%N).
     { destruct h as [|[|[|[|h]]]];try reflexivity;lia. }
     change (cellsW Y+0=cellsW X+b2n (2<=?h)%nat)%N in Cells. lia.
   + rewrite dg_app. change (c7toks (keyE h) b ++ K = lin3k_phi.stk ([1]++(dg Y++dg [lastP h]))).
   rewrite stk_join, stk_join, <- app_assoc. cbn [bitN] in J.
   destruct h as [|[|[|[|h]]]];try lia;
    cbn [lastP dg pdig keyE c7toks lin3k_phi.stk map rev app Nat.leb bitN] in J |- *;
    rewrite ?Nat.add_0_r,?Nat.add_1_r in J; rewrite J; reflexivity.
Qed.
End lin3e354_saved.

Module lin3e356_saved.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e82_word lin3e107_cfold lin3e196_short lin3e190_merge lin3c3_marker lin3s7_blk lin3d0_closure
 lin3e197_span lin3e204_marker lin3e204_body lin3e136_gap lin3e107_cons lin3e93_sweep.
Lemma normal_sum W x U n k G :
 3<=x ->
 (forall l y r,
  resume l (lin3k_phi.stk (1::dg U)) (3+n) x y r -[tm]->*
  cfgK KE [0] W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r)) ->
 3*k+(3+n)+cl KE [0] W + N.to_nat G = 3+n+rl (enc (2::dg U))+(x-2).
Proof.
 intros X R.
 assert (T:forall l r,
   cfgR l (3+n) (enc (2::dg U)) (([S0]^^(x-2) ++ mk6 ++ [S0]^^1 ++ mk6) *> r) -[tm]->*
   cfgR l (3*k+(3+n)) (regP [0] W) ((tc tE ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^1 ++ mk6) *> r)).
 { intros l r. specialize (R l 3 r). rewrite body,post_split in R by lia.
   rewrite !Str_app_assoc. exact R. }
 apply conserve_R in T. rewrite !length_app,!len_p1 in T.
 change (cl KE [0] W) with (rl (regP [0] W)+length (tc tE)). change Sym with sym in *. lia.
Qed.
Lemma saved_width q V B X n h U :
 stopped q V B X n h -> length U=S q ->
 (cellsW U=cellsW X+N.of_nat h)%N ->
 3+n+rl (enc (2::dg U))=B+6.
Proof.
 intros (_ & LX & _ & _ & Full & _) L C.
 unfold full in Full. rewrite cl_P in Full by (discriminate || reflexivity).
 cbn [hc tlen kT tc length] in Full.
 change (3+n+(5+rl (enc (dg U)))=B+6). rewrite rl_dg,L. lia.
Qed.
End lin3e356_saved.

Module lin3e356_width.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3d27_death lin3e13_turn lin3e16_res lin3e78_old lin3b1_jump lin3e82_word
 lin3e107_cfold lin3c3_marker lin3e205_pair lin3e106_width lin3e107_cons lin3e205_turn lin3e93_sweep.
Definition packetK (ch:nat*list ps) := chK (snd ch)++[0;fst ch].
Definition pair_width ka i :=
 lsLen (packetK (lin3e78_old.chk ka i))+lsLen (packetK (lin3e78_old.chk ka (S i))).
Lemma unpack_pair ka i u l r :
 input ka i u l r = lin3w_wipe.CHr l
  ([2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))) [Tp] r.
Proof.
 unfold input. destruct (lin3e78_old.chk ka i) as [n W].
 destruct (lin3e78_old.chk ka (S i)) as [m Y].
 cbn [resN packetK fst snd].
 rewrite <- (pass_chunk l m _ Y eq_refl),<- (pass_chunk _ n _ W eq_refl).
 rewrite !lin3d27_death.CHr_ls. unfold packetK. rewrite !app_assoc. reflexivity.
Qed.
Lemma arrival_width ka i u c X n :
 (forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r) ->
 n+cl K1 [0] X+gap4 ka i u c+3=u+pair_width ka i.
Proof.
 intro A.
 set (K:=[2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))).
 set (B:=tc t1++[S0]^^(gap4 ka i u c)++mk6).
 assert (R:forall l r,
  lf C (lsL K) ([S1;S0]++rsL [Tp]++[]) l r -[tm]->*
  lf C ([S0;S0]++[S1]^^n) ([S1;S0]++rsL (regP [0] X)++B) l r).
 { intros l r. rewrite <-CHr_lf,<-cfgR_lf. unfold K,B.
   rewrite <-unpack_pair,!Str_app_assoc. apply progress_evstep. exact (A l r). }
 apply width_cons in R. unfold K,B in R.
 rewrite lsL_len,!lsLen_app,!length_app,!len_p1,!rsL_len in R.
 change (rl [Tp]) with 1 in R. change (length mk6) with 6 in R.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [lsLen length] in R. lia.
Qed.
End lin3e356_width.

Module lin3e364_width.
Import lin3r_round lin3t_round lin3d31_child lin3e13_turn lin3e21_pass lin3e35_kap lin3e36_res lin3b1_jump lin3e89_arr lin3c9_glue lin3e356_width
 lin3e16_res lin3e78_old lin3e35_cst lin3e16_child lin3e106_width lin3r_count lin3r19_jump.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma stack_length L : Forall (le 2) L -> rl (lin3r_count.dec L)=kc L.
Proof.
 intro H. induction H as [|x l X _ IH];[reflexivity|].
 cbn [lin3r_count.dec kc]. rewrite rl_app,IH. unfold Dt.
 destruct (Nat.eqb_spec x 2);[change (rl [T0]) with 3%nat;lia|].
 rewrite rl_app,rl_rep. change (rl [T1]) with 4%nat. lia.
Qed.
End lin3e364_width.

Module lin3r5_chain.
Import List lin3k_phi.
Lemma Lp_S p : Lp (S p) = 4 * Lp p + 1.
Proof. reflexivity. Qed.
Local Open Scope N_scope.
End lin3r5_chain.

Module lin3e357_left.
Import lin3r_round lin3k_phi lin3d26_debris lin3d27_death lin3d31_child lin3b1_jump lin3e196_short lin3c9_glue lin3s_frame lin3d0_closure
 lin3e106_width lin3e356_saved lin3e354_saved.
Lemma stk_len ds : lsLen (lin3k_phi.stk ds)=rl (enc ds).
Proof.
 induction ds as [|a ds IH];[reflexivity|].
 change (lsLen (lin3k_phi.stk ds++[a+2])=rl (lin3k_phi.dt a++enc ds)). rewrite lsLen_app,rl_app,IH.
 cbn [lsLen]. destruct a;[change (rl (lin3k_phi.dt 0)) with 3;lia|]. cbn [lin3k_phi.dt]. rewrite rl_app,rl_rep.
 change (rl [T1]) with 4. lia.
Qed.
Lemma parent_len q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (enc (dg X++[0]))=Some (2::b::K) ->
 lsLen (c7toks (keyE h) b++K++[0;3+n])=B+7.
Proof.
 intros H A T. destruct (saved_cells _ _ _ _ _ _ _ _ H A T) as (U & L & _ & C & E).
 pose proof (saved_width _ _ _ _ _ _ U H L C) as W.
 rewrite app_assoc,E,lsLen_app,stk_len.
 change (rl (enc (1::dg U))) with (4+rl (enc (dg U))).
 change (3+n+(5+rl (enc (dg U)))=B+6) in W. cbn [lsLen]. lia.
Qed.
Definition shed p := lin3d26_debris.dstk (Mdeath p 2).
Lemma shed_four p : (Z.of_nat (lsLen (shed p)) mod 4=0)%Z.
Proof.
 induction p as [|p IH];[reflexivity|].
 unfold shed in *. rewrite Mdeath_cons. cbn [lin3d26_debris.dstk].
 rewrite lsLen_app. cbn [lsLen]. rewrite lin3r5_chain.Lp_S. lia.
Qed.
End lin3e357_left.

Module lin3e484_packet.
Import lin3k_phi lin3e13_turn lin3b1_jump lin3r20_round lin3e82_word lin3r20_jumpc lin3e21_reg lin3d14_kappa lin3s7_blk lin3e356_width lin3e136_gap
 lin3e19_head lin3e19_can lin3e19_land lin3e21_pass lin3e106_width lin3e357_left lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma packet_cells (h n:nat) w : NF w -> (h<=1)%nat ->
 lsLen (packetK (n,chW h w))=(6*length w+15+N.to_nat (cellsW w)+h+n)%nat.
Proof.
 intros F H. unfold packetK,chK,chD. cbn [snd fst].
 rewrite lsLen_app,stk_len. unfold chW. rewrite dg_rp by assumption.
 rewrite rl_enc. cbn [length dsum lsLen]. rewrite !length_app,!dsum_app.
 pose proof (rl_dg w) as D. rewrite rl_enc in D.
 cbn [length dsum]. rewrite length_app,dsum_app. cbn [length dsum]. lia.
Qed.
Lemma digit_price p (y:N) :
 (y mod 4=0 -> y<2*4^N.of_nat (S p) ->
 let w:=lowW y p in let h:=hOf p y in
 3*(valW w+offO p h)=y+sD w+2+h)%N.
Proof.
 intros M H w h. destruct (lin3e19_can.dec_val p y M H) as [D V].
 pose proof (T_rel w) as T. pose proof (Lp_Z p) as L. rewrite <-p4_Zr in L.
 fold h w in D,V. unfold offO,offR. cbn [isOdd levF].
 unfold hvO in V. destruct D as [D|D];rewrite D in V |- *;
   rewrite ?LpN_eq;cbn [N.eqb Pos.eqb];lia.
Qed.
Lemma count_packet p (y:N) :
 (y mod 4=0)%N -> (y<2*4^N.of_nat (S p))%N ->
 (Z.of_N y+6*Z.of_nat p+10<=2*p4 (S p)) ->
 let w:=lowW y p in let h:=hOf p y in
 let n:=(3+(3*N.to_nat (lin3e21_pass.s0N p-(valW w+offO p h))+2))%nat in
 Z.of_nat (lsLen (packetK (n,chW (N.to_nat h) w)))=
 4*Z.of_nat p+10+2*p4 (S p)-Z.of_N y.
Proof.
 intros M U A w h n.
 pose proof (digit_price p y M U) as V.
 destruct (lin3e19_can.dec_val p y M U) as [D _]. fold h w in D,V.
 pose proof (NF_lowW y p) as F. fold w in F.
 pose proof (lowW_length y p) as L. fold w in L.
 pose proof (lin3s7_cells.cellsW_sD w) as X. rewrite (nfrz_NF _ F),L in X.
 pose proof (lin3r14_win.sD_NF_bnd w F) as T. rewrite L in T.
 pose proof (p4_Lp p) as Q. rewrite packet_cells by (assumption || lia).
 rewrite L. unfold n, lin3e21_pass.s0N. rewrite LpN_eq. lia.
Qed.
End lin3e484_packet.

Module lin3e484_width.
Import lin3t_round lin3k_phi lin3e13_turn lin3e16_res lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3b1_jump
 lin3e82_word lin3e36_ar lin3e196_spill lin3e196_short lin3s7_blk lin3e356_width lin3e106_width lin3e364_width lin3e89_arr lin3e484_packet
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma signal ka i : (3<=ka)%nat ->
 strength ka i=2*Z.of_N (GK ka i)+6*pZ ka+14.
Proof.
 intro K. unfold strength. rewrite (o_sZ ka i K),(GKZ ka K).
 unfold Gz,pZ. pose proof (PZ ka K). ring_simplify. lia.
Qed.
Theorem generated_width ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 Z.of_nat (lsLen (packetK (lin3e78_old.chk ka i)))=Z.of_N (GK ka i)+7*pZ ka+21.
Proof.
 intros K J. pose proof (fresh_bounds ka i K J) as F.
 pose proof (signal ka i K) as A.
 set (y:=(Cn (P0K ka)-GK ka i)%N).
 assert (E:2*Z.of_N y+strength ka i+8=4*p4 (S (P0K ka))).
 { unfold y,strength. rewrite (o_YZ ka i K J),p4_eq,(WWZ ka K). ring. }
 assert (L:Z.of_N y+6*Z.of_nat (P0K ka)+10<=2*p4 (S (P0K ka)))
  by (unfold PbK in F;lia).
 pose proof (count_packet (P0K ka) y (divisible ka i K J) (o_lt ka i K J) L) as C.
 unfold lin3e78_old.chk,nk,Wk,wk,hk,Yk. rewrite (gk_GK ka K 0 i).
 replace (0+i)%nat with i by reflexivity. fold y. rewrite C. unfold pZ in *. lia.
Qed.
Lemma packet_round W B : rnd W=(B,false,true) ->
 (lsLen (chK W)+2=6*length B+N.to_nat (cellsW B)+8)%nat.
Proof.
 intro R. pose proof (lin3k_phi.bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
 rewrite R in T. cbn [app addLast] in T. apply roundT_cells in T.
 change (rl (chX W)+tlen tE+4=rl (regP [] B)+tlen tE+3)%nat in T.
 rewrite chX_dec,rl_regP in T by reflexivity.
 change (S (rl (lin3r_count.dec (chK W)))+tlen tE+4=
 6*length B+N.to_nat (cellsW B)+8+hc []+tlen tE+3)%nat in T.
 rewrite (stack_length _ (chK_ge2 W)) in T.
 change (kc (chK W)) with (lsLen (chK W)) in T. cbn [hc rl rtl] in T. lia.
Qed.
Lemma bridge_size ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 bridgeGap ka i=strength ka i+Z.of_N (GK ka i)+3*pZ ka+11.
Proof.
 intros K J. pose proof (packet_round _ _ (birth ka i)) as A.
 pose proof (generated_width ka i K J) as W. unfold packetK in W.
 rewrite lsLen_app in W. cbn [lsLen] in W.
 rewrite (proj1 (fresh_E ka i K J)) in A.
 unfold bridgeGap,sent,token,PbK,pZ in *. lia.
Qed.
Lemma pre_value ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 atV ka i=29*Z.of_N (GK ka i)+2*dZK ka-3*pZ ka-11.
Proof.
 intros K J. unfold atV. rewrite (bridge_size ka i K J), (signal ka i K),(signal ka (S i) K).
 pose proof (gk_GK ka K i 1) as A. cbn [gk] in A. rewrite Nat.add_1_r in A.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold dZK. lia.
Qed.
End lin3e484_width.
