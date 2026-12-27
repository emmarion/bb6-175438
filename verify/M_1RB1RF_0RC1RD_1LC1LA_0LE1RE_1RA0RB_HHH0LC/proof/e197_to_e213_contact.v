(* 18 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 e106_to_e194_cut e115_to_e362_gate e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e17_to_f74_low e196_balance_to_balance
 e196_to_e205_collision e197_bounds_to_dash e26_to_e485_digits e27_to_e28_merge e30_to_e40_chk e36_to_e78_old e48_to_e88_norm e54_to_e121_law
 e74_to_e196_spill e82_to_e90_run e83_to_e89_tokj e86_to_e90_vfin e89_arr_to_arr e89_to_e701_range e90_dig_to_inv e92_to_e509_factor e93_to_e612_life
 s_collision_to_shed.
From L3 Require lin3e212_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e197_span.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res
 lin3e78_old lin3e96_ind lin3e137_cnt lin3e82_word lin3e136_gap lin3e196_born lin3e98_train lin3c3_marker lin3e197_turn lin3e197_bounds lin3e197_dash
 lin3e136_d1 lin3e12_place lin3c9_glue lin3e93_sweep.
Definition leave m (irr:bool) L gd R n h b K x Z j :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  let l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))) in
  let parent := ls l (c7toks (keyE h) b ++ K ++ [0;3+n]) in
  cfgR (ls parent [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> R).
Definition opening_result ka i X n h b K c x Z j :=
  let p := P0K ka in let G := left_gap ka i c in
  opening_data ka i X n h b K c /\ drop_spec p G x /\ out_spec p G Z j.
Lemma wide_floor p G : permit p G ->
  (12*Z.of_nat (wide p) <= afterE p G)%Z.
Proof.
  intro H. destruct (shrink_info _ _ H) as (M & E & U).
  destruct (AnyE_dts (p-1) (afterI p G) (N.of_nat (shrink p G))
    (12 * Z.of_nat (p+(p-1)+2))%Z M ltac:(lia) ltac:(unfold afterI;lia)) as (_ & T & _).
  unfold afterE,wide. destruct H. lia.
Qed.
Definition toll p G :=
 (afterE p G + p4 (S (wide p)) + 8*Z.of_nat (Lp (wide p-1)) + 8)%Z.
Definition top_exit p G :=
 (Z.of_nat (span p G) + afterE p G + p4 (S (wide p)) - 4*Z.of_nat (wide p) - 4)%Z.
Definition behind q g r :=
  [S0]^^(6*Lp (q-1)) *> trainR (dtr (q-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Theorem large_death p G Z j gd : permit p G -> out_spec p G Z j ->
  (toll p G <= Z.of_nat gd)%Z ->
  forall l r, exists y,
  cfgR l j (regP [0] Z) (tc t1 *> [S0]^^gd *> r) -[tm]->+
    lin3w_wipe.CHr l [2;y] [Tp] (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r) /\
    Z.of_nat y = top_exit p G /\ 2<=y.
Proof.
 intros H (L & E & B) U l r.
 pose proof (wide_floor _ _ H) as Y. pose proof (proj1 H) as P.
 assert (Q : 2<=wide p) by (unfold wide;lia).
 assert (F : (0<=p4 (S (wide p)))%Z) by (rewrite p4_Lp;lia).
 set (V := (afterE p G-Z.of_nat gd)%Z).
 assert (T : Rep (K1,[0],wide p,V) Z (N.of_nat gd)).
 { split; [intro J; rewrite J in L; cbn in L; lia|].
   split; [exact L|]. split; [reflexivity|]. unfold Eh,V. cbn [hv]. lia. }
 unfold toll in U.
 destruct (death_1 0 (wide p) _ _ _ Q T ltac:(unfold V;lia) ltac:(lia)
   ltac:(unfold gdead,V;lia) l j r) as (y & A & C).
 rewrite Nat2N.id in A.
 replace (gdead (wide p) V) with (Z.of_nat gd - toll p G)%Z in A by (unfold gdead,toll,V;lia).
 exists y. split.
 - replace (6*Lp (wide p-1)+2) with (2+6*Lp (wide p-1)) in A by lia.
   exact A.
 - unfold top_exit, V in *. lia.
Qed.
Lemma large_drop p G x : permit p G -> drop_spec p G x -> 2 <= x.
Proof.
 intros (P & B & L & U) H.
 pose proof (lift_cost p ltac:(lia)) as T.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 pose proof (small_bk p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink in H.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 lia.
Qed.
Definition resume l A np x y r :=
 lin3w_wipe.cfgr l np (List.fold_left (fun w t => lin3r_round.wstep t w)
   ([2;y;2;x] ++ A) [Tp]) r.
Theorem parent_return p G Z j gd x A np l r :
 permit p G -> out_spec p G Z j -> drop_spec p G x -> Forall (le 2) A ->
 (toll p G <= Z.of_nat gd)%Z ->
 exists y, Z.of_nat y = top_exit p G /\
 cfgR (ls (ls l (A ++ [0;np])) [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> r)
   -[tm]->+ resume l A np x y (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r).
Proof.
  intros H J D T U. pose proof (large_drop _ _ _ H D) as B.
  destruct (large_death _ _ _ _ _ H J U (ls (ls l (A ++ [0;np])) [2;x]) r) as (y & R & E & Y).
  exists y. split; [exact E|].
  eapply progress_evstep_trans; [exact R|].
  pose proof (lin3w_wipe.resume_parent l np A [2;y;2;x] [Tp]
    (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r)
    ltac:(repeat constructor;lia) T eq_refl) as W.
  unfold lin3w_wipe.CHr in *. rewrite lin3c9_glue.ls_app in W. exact W.
Qed.
End lin3e197_span.

Module lin3e204_digits.
Import lin3k_phi lin3d31_child lin3e17_any lin3e196_short lin3c9_glue lin3s_frame.
Definition bitN (b:bool) := if b then 1 else 0.
Lemma stk_join D F : lin3k_phi.stk (D++F) = lin3k_phi.stk F ++ lin3k_phi.stk D.
Proof. unfold lin3k_phi.stk. rewrite map_app,rev_app_distr. reflexivity. Qed.
Lemma digits X ci : forall a L b K Y co e, ~In pBp X ->
 lin3s_frame.psweep (a::L) (lin3k_phi.enc (dg X ++ [0])) = Some (2::b::K) ->
 rndc ci X = (Y,co,e) ->
 (b + bitN ci)::K = lin3k_phi.stk (dg Y) ++ (a+bitN co)::L.
Proof.
 induction X as [|x X IH]; intros a L b K Y co e H S R.
 - cbn in S,R. inversion S. inversion R. reflexivity.
 - apply Decidable.not_or in H as [P Q].
   destruct (rndc ci X) as [[W u] v] eqn:M.
   destruct x; try congruence; cbn [rndc] in R; rewrite M in R;
    inversion R; subst Y co e;
    cbn [dg pdig app lin3k_phi.enc dt repeat lin3s_frame.psweep] in S;
    specialize (IH _ _ b K W u v Q S eq_refl);
    rewrite IH; cbn [dg]; rewrite stk_join, <- app_assoc;
    destruct u; cbn [cy pre pinc pdig lin3k_phi.stk map rev app bitN];
    rewrite ?Nat.add_0_r,?Nat.add_1_r; reflexivity.
Qed.
Definition lastP h := match h with 0=>pC | 1=>pD | 2=>lin3k_phi.pA | _=>pB end.
Theorem saved q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (lin3k_phi.enc (dg X++[0]))=Some (2::b::K) ->
 exists W, length W=S q /\ Ew W=(4*V+4)%Z /\
    c7toks (keyE h) b ++ K = lin3k_phi.stk (1::dg W).
Proof.
 intros (_ & L & P & D & _ & H) U T.
 destruct (rndc (2<=?h) X) as [[Y o] e] eqn:R.
 pose proof (digits _ _ _ _ _ _ _ _ _ P T R) as J.
 destruct (rndc_law _ _ _ _ _ P R) as (M & _ & A & _).
 pose proof (Ew_ub Y) as N. rewrite M in N.
 assert (o=false) by (destruct o,(2<=?h);cbn [b2z] in A;try reflexivity;lia).
 subst o. exists (Y++[lastP h]). split;[rewrite length_app; cbn [length];lia|].
 split.
 - rewrite Ew_app. destruct h as [|[|[|[|h]]]];try lia;
   cbn [length Ew lastP edg Nat.leb b2z] in A |- *;
   change (4^Z.of_nat 1)%Z with 4%Z;lia.
 - rewrite dg_app. change (c7toks (keyE h) b ++ K = lin3k_phi.stk ([1]++(dg Y++dg [lastP h]))).
   rewrite stk_join, stk_join, <- app_assoc. cbn [bitN] in J.
   destruct h as [|[|[|[|h]]]];try lia;
    cbn [lastP dg pdig keyE c7toks lin3k_phi.stk map rev app Nat.leb bitN] in J |- *;
    rewrite ?Nat.add_0_r,?Nat.add_1_r in J; rewrite J; reflexivity.
Qed.
End lin3e204_digits.

Module lin3e204_body.
Import lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3e17_any lin3c3_marker lin3d14_kappa lin3e93_sweep lin3d0_closure lin3e197_span
 lin3e204_digits lin3e90_inv lin3e90_run lin3e90_pair lin3e126_dv.
Definition postY y r := rs (tl0 (repeat Tp (y-2)++[T1;T0])) r.
Lemma body W x y l n r : 3<=x ->
 resume l (lin3k_phi.stk (1::dg W)) n x y r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r).
Proof.
 intro X. unfold resume. rewrite fold_left_app.
 change (lin3w_wipe.cfgr l n
  (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (x-2)++T1::T0::tl0 (repeat Tp (y-2)++[T1;T0]))) r = cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r)).
 replace (x-2) with (S (x-3)) by lia.
 erewrite fw_walk by (apply walk_stk; [discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold lin3w_wipe.cfgr,lin3w_wipe.CHr,cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs (T1 :: T0 :: tl0 (repeat Tp (y - 2) ++ [T1; T0])) r) with (S0 >> (mk6 *> postY y r)). rewrite zeros_snoc'. reflexivity.
Qed.
Definition cap q := 2*q*(1+2*q)+4*(2+2*q).
Lemma capD Y a :
 potD 1 (dg (Y++[a])) <= cap (length Y).
Proof.
 rewrite dg_app. unfold cap.
 assert (E: dg [a]<>[]) by (destruct a;discriminate).
 assert (T: Nat.even (length (dg [a]))=true) by (destruct a;reflexivity).
 pose proof (potD_dgE Y 1 _ E T) as P.
 destruct a;cbn [dg lastP pdig app potD Nat.even length] in *;lia.
Qed.
Lemma stats q W V : length W=S q -> Ew W=(4*V+4)%Z -> (0<V)%Z ->
 Inv (dg W) /\ potD 1 (dg W)<=cap q /\ length (dg W)=2*q+2 /\
 (2*fs (dg W) = 2*p4 (S q)-4-2*V)%Z.
Proof.
 intros L E P. split;[apply AD_dg;lia|]. split.
 - destruct W using rev_ind; [discriminate|]. rewrite length_app in L. cbn [length] in L.
   replace q with (length W) by lia. apply capD.
 - rewrite dg_len',L. split;[lia|]. unfold fs,fin.
   destruct (stD_dg W 0 0) as [_ F]. rewrite L in F. rewrite p4_eq. lia.
Qed.
End lin3e204_body.

Module lin3e204_marker.
Import lin3r_round lin3k_phi lin3d25_train lin3w_episodes lin3e82_word lin3e136_gap lin3c3_marker lin3e51_wake lin3e50_btrain lin3e93_sweep
 lin3e204_body.
Definition headroom q := 16*q+24.
Definition postI I y := (4*I+4-Z.of_nat (y-2))%Z.
Definition restE z I r :=
 [S0]^^(6*Lp (z-1)) *> trainR (dts (z-1)) (Db *> [S0]^^(Z.to_nat (gdead z I)) *> mk6 *> r).
Lemma post_split y r : 3<=y -> postY y r = [S0]^^(y-2) *> mk6 *> r.
Proof.
 intro H. unfold postY. replace (y-2) with (S (y-3)) by lia.
 cbn [tl0 repeat app]. rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Lemma mark q I :
 (16*Z.of_nat q+24 <= I)%Z ->
 vmk (KE,[0],q,I) (N.of_nat (headroom q)) =
 Some (KE,[0],S q,(4*I+4-Z.of_nat (headroom q))%Z).
Proof.
 intro H. unfold vmk. rewrite nat_N_Z. unfold lval,headroom. cbn [hv].
 destruct (bres_spec I) as (d & D & B).
 destruct (bres I) as [|[|[|[|a]]]];try lia;
 repeat match goal with |- context[(?u <=? ?v)%Z] => rewrite (proj2 (Z.leb_le u v) ltac:(lia)) end; reflexivity.
Qed.
End lin3e204_marker.

Module lin3e204_room.
Import lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e136_gap lin3e196_short lin3e197_turn
 lin3e197_bounds lin3e197_dash lin3e93_sweep lin3e204_body.
Definition debit q := 4*(cap q+1)+32*q+8.
Lemma exp_room p : 10<=p -> (Z.of_nat (debit (S p))+10 <= p4 (S p))%Z.
Proof.
 intro E. induction p as [|p I] ; [lia|].
 destruct (Nat.eq_dec (S p) 10) as [H|H].
 - rewrite H. vm_compute. discriminate.
 - specialize (I ltac:(lia)). rewrite base_scale.
   unfold debit,cap in *. nia.
Qed.
Lemma drop_range p G x : permit p G -> drop_spec p G x -> G <= x /\ (Z.of_nat x <= Z.of_nat G + Z.of_nat (gap1 p)+4)%Z.
Proof.
 intros (P & B & L & U) H.
 pose proof (lift_cost p ltac:(lia)) as T.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 pose proof (small_bk p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink in H.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia) (Lp p-2) ltac:(lia)) as F. fold (upcost p) in F. lia.
Qed.
Definition backI q V x := (p4 (S q)-2-2*V-Z.of_nat x)%Z.
Theorem room ka i c x : 3<=ka -> S i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z.
Proof.
 intros H I C D q V.
 pose proof (enabled _ i c H ltac:(lia) C) as M.
 destruct (drop_range _ _ _ M D) as [X Y].
 destruct M as (A & B & J & _).
 pose proof (gap_range _ _ H I) as T. pose proof (first_room _ _ H I) as U.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_scale (P0K ka) ltac:(lia)).
 unfold q,V,backI,atV,PbK in *. unfold surplus in J.
 rewrite base_scale. pose proof (p4_Lp (P0K ka)).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)). repeat split;lia.
Qed.
End lin3e204_room.

Module lin3e204_end.
Import lin3r_round lin3w_wipe lin3e35_kap lin3e17_any lin3e196_short lin3e93_sweep lin3e204_room lin3e204_marker.
Definition far_enough ka y := (64*p4 (S (PbK ka)) <= Z.of_nat y)%Z.
Lemma far_large ka z y : PbK ka+3<=z -> (p4 (S z)<=Z.of_nat y)%Z -> far_enough ka y.
Proof.
 intros L H. unfold far_enough. rewrite p4_eq in *.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (S (S (S (PbK ka)))))) (Z.of_nat (S z)) ltac:(lia) ltac:(lia)) as U.
 rewrite p4S,p4S,p4S in U. lia.
Qed.
Definition endI ka i x y := postI (backI (PbK ka) (atV ka i) x) y.
Definition dead ka i x y l u r :=
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S (PbK ka)) (endI ka i x y) r).
End lin3e204_end.

Module lin3e204_normal.
Import lin3r_rules lin3t_round lin3d31_child lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e196_short lin3e15_psi lin3c3_marker lin3e197_turn
 lin3c9_glue lin3e93_sweep lin3e197_span lin3e204_digits lin3e93_hd0 lin3e204_body lin3e204_room lin3e82_tok.
Definition back ka i x : sst := (KE,[0],PbK ka,backI (PbK ka) (atV ka i) x).
Theorem normalize ka i X n h b K c x Z j :
 3<=ka -> S i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 exists W G k, Rep (back ka i x) W G /\ okG W /\ (1<=idx W)%N /\
  forall l y r,
  resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
  cfgS (back ka i x) W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r).
Proof.
 intros A I ((Stop & _ & C & T & _) & D & _).
 destruct (room ka i c x A I C D) as (Q & M & P & F).
 destruct (saved _ _ _ _ _ _ _ _ Stop P T) as (U & L & E & J).
 destruct (lin3e204_body.stats _ _ _ L E P) as (InvU & Pot & Len & V).
 pose proof (p4pos (P0K ka)). rewrite <- p4_eq in H.
 unfold debit in M. unfold backI in F.
 assert (B:(0<p4 (S (PbK ka)))%Z) by (rewrite p4_eq;apply p4pos).
 destruct (finish2c tE _ _ _ (or_introl eq_refl) InvU Pot Len Q ltac:(lia))
   as (a & W & k & d & Ha & Ok & Id & Lw & EwW & Cd & R).
 pose proof (Ew_ub W) as Upper. rewrite Lw,<-p4_eq in Upper.
 rewrite <-p4_eq in EwW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EwW by lia;lia).
 subst a. exists W,(N.of_nat (x-2-d)),k. split.
 - split;[intro O;subst W;discriminate || (cbn in Lw;lia)|].
   split;[exact Lw|]. split;[reflexivity|].
   unfold Eh,backI. cbn [hv]. rewrite Lw,<-p4_eq. pose proof (base_scale (P0K ka)). unfold PbK in *. lia.
 - split;[exact Ok|]. split;[exact Id|].
   intros l y r. rewrite J,body by lia. rewrite Nat2N.id.
   replace (x-2) with (d+(x-2-d)) at 1 by lia. rewrite zsplit.
   exact (R l (3+n) ([S0]^^(x-2-d) *> mk6 *> postY y r)).
Qed.
End lin3e204_normal.

Module lin3e205_fall.
Import lin3r_rules lin3r_round lin3w_wipe lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3c3_marker lin3e197_turn lin3e197_bounds
 lin3e93_sweep lin3e204_marker lin3e38_lvk.
Definition left3 p := Z.to_nat (2*p4 (S p)).
Definition spent p G := gdead p (Ew (W0 p)-Z.of_nat G).
Theorem fall p G : 10<=p -> (9*p4 (S p)<=Z.of_nat G)%Z ->
 3<=left3 p /\ (0<=spent p G)%Z /\
 forall l r, launch p l G (mk6 *> r) -[tm]->*
 lin3w_wipe.CHr l [2;left3 p] [Tp] (restE p (Ew (W0 p)-Z.of_nat G) r).
Proof.
 intros P A.
 destruct (W0_facts p ltac:(lia)) as (_ & L & B & X & _ & E).
 pose proof (lin3e35_cst.cellsW_le (W0 p)) as C. rewrite L in C.
 pose proof (p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (first_scale p ltac:(lia)) as K. unfold gap1 in K.
 assert (D:(0<=spent p G)%Z) by (unfold spent,gdead;lia).
 split; [unfold left3;lia|]. split;[exact D|].
 assert (J:Rep (KE,[0],p,(Ew (W0 p)-Z.of_nat G)%Z) (W0 p) (N.of_nat G)).
 { split;[exact B|]. split;[exact L|]. split;[reflexivity|]. unfold Eh. cbn [hv];lia. }
 intros l r.
 destruct (death_E 0 p _ _ _ ltac:(lia) J ltac:(lia) ltac:(lia) D l 2 (mk6 *> r)) as (x & T & Y).
 rewrite cl_P in Y by (try discriminate;reflexivity).
 change (hc [0]) with 3 in Y. change (tlen (kT KE)) with 0 in Y.
 replace (left3 p) with x by (unfold left3;lia).
 rewrite Nat2N.id in T. unfold launch. rewrite X. exact T.
Qed.
End lin3e205_fall.

Module lin3e205_four.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d27_death lin3d31_child lin3e35_kap lin3e36_res lin3e17_any
 lin3e82_word lin3e196_short lin3e196_born lin3e15_psi lin3c3_marker lin3e197_turn lin3e197_bounds lin3c9_glue lin3e93_sweep lin3d0_closure
 lin3e204_digits lin3e93_hd0 lin3e205_collision lin3e204_room lin3e204_normal lin3e204_body lin3e205_fall lin3e82_tok.
Definition fourth ka i : sst :=
 (KE,[0],PbK ka,(2*p4 (S (P0K ka))-2-2*atV ka i)%Z).
Lemma start4 ka i :
 3<=ka -> S i<=i0K ka ->
 let x:=left3 (P0K ka) in let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z /\
 back ka i x=fourth ka i.
Proof.
 intros A B x q V. pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_room _ _ A B). pose proof (gap_range _ _ A B).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)).
 unfold back,fourth,q,x,V,backI,atV,left3,PbK. rewrite base_scale.
 repeat split;try lia. f_equal. lia.
Qed.
Lemma single_body W x l n r : 3<=x ->
 lin3w_wipe.cfgr l n (fold_left (fun w t=>wstep t w)
   ([2;x]++lin3k_phi.stk (1::dg W)) [Tp]) r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> r).
Proof.
 intro H. rewrite fold_left_app. cbn [fold_left]. unfold lin3r_round.wstep.
 replace (x-2) with (S (x-3)) by lia.
 change (lin3w_wipe.cfgr l n (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (S (x-3))++[T1;T0])) r =
  cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(S (x-3)) *> mk6 *> r)).
 erewrite fw_walk by (apply walk_stk;[discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold lin3w_wipe.cfgr,lin3w_wipe.CHr,cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Theorem wake4 ka i X n h b K c :
 3<=ka -> S i<=i0K ka -> opening_data ka i X n h b K c ->
 exists W G k, Rep (fourth ka i) W G /\ okG W /\ (1<=idx W)%N /\
  forall l r,
  lin3w_wipe.CHr (below l n h b K) [2;left3 (P0K ka)] [Tp] r -[tm]->*
  cfgS (fourth ka i) W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> r).
Proof.
 intros A I (Stop & _ & C & T & Hstack).
 destruct (start4 ka i A I) as (Q & M & (P & F) & E4).
 rewrite <- E4. set (x:=left3 (P0K ka)) in *.
 destruct (saved _ _ _ _ _ _ _ _ Stop P T) as (U & L & E & J).
 destruct (lin3e204_body.stats _ _ _ L E P) as (InvU & Pot & Len & V).
 pose proof (p4pos (P0K ka)). rewrite <- p4_eq in H.
 unfold debit in M. unfold backI in F.
 assert (B:(0<p4 (S (PbK ka)))%Z) by (rewrite p4_eq;apply p4pos).
 destruct (finish2c tE _ _ _ (or_introl eq_refl) InvU Pot Len Q ltac:(lia))
   as (a & W & k & d & Ha & Ok & Id & Lw & EwW & Cd & R).
 pose proof (Ew_ub W) as Upper. rewrite Lw,<-p4_eq in Upper.
 rewrite <-p4_eq in EwW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EwW by lia;lia).
 subst a. exists W,(N.of_nat (x-2-d)),k. split.
 - split;[intro O;subst W;discriminate || (cbn in Lw;lia)|].
   split;[exact Lw|]. split;[reflexivity|].
   unfold Eh,backI. cbn [hv]. rewrite Lw,<-p4_eq. pose proof (base_scale (P0K ka)). unfold PbK in *. lia.
 - split;[exact Ok|]. split;[exact Id|].
   intros l r. unfold below. rewrite lin3d27_death.CHr_ls. rewrite (app_assoc (c7toks (keyE h) b) K [0;3+n]).
   eapply evstep_trans; [exact (lin3w_wipe.resume_parent l (3+n) (c7toks (keyE h) b++K) [2;x] [Tp] r ltac:(repeat constructor;lia) Hstack eq_refl)|].
   rewrite J,single_body by lia. rewrite Nat2N.id.
   replace (x-2) with (d+(x-2-d)) at 1 by lia. rewrite zsplit.
   exact (R l (3+n) ([S0]^^(x-2-d) *> mk6 *> r)).
Qed.
End lin3e205_four.

Module lin3e205_arrival.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e136_gap lin3e196_short lin3e17_val
 lin3e98_train lin3e51_wake lin3e197_turn lin3e93_sweep lin3e204_room lin3e50_btrain lin3e205_fall lin3e205_four lin3e121_law lin3e48_abse lin3e49_te.
Lemma end_any w G :
 w <> [] -> (G mod 4 <= 2)%N -> (1 <= Ew w - Z.of_N G)%Z ->
 exists X k, length X = length w+2 /\
   Ew X = (16 * (Ew w - Z.of_N G) + 16)%Z /\
   forall l n rr, cfgR l n (regU [0] w) ([S0]^^(N.to_nat G) *> Db *> rr) -[tm]->*
     cfgR l (3*k+n) (regP [0] X) (tc t1 *> rr).
Proof.
 intros A B C.
 destruct (lin3e98_train.jumpE [0] ltac:(repeat constructor) tE (or_introl eq_refl) w G A ltac:(lia))
   as (Y & j & L & E & _ & R).
 exists (Y ++ [pb (G mod 4);pD]),j. split; [rewrite length_app; cbn [length]; lia|].
 split; [rewrite Ew_pbD by lia; lia|].
 intros l n r. eapply evstep_trans; [exact (R l n (Db *> r))|].
 pose proof (ident_b [0] Y (G mod 4) l (3*j+n) r ltac:(lia)) as T.
 unfold rg in T. unfold regU. rewrite T. apply evstep_refl.
Qed.
Definition delta ka i := (2*p4 (S (P0K ka))-2-2*atV ka i)%Z.
Definition arriveV ka i := (16*absI (delta ka i) (dtsN (P0K ka))+16)%Z.
Lemma gap_even W G ka i : Rep (fourth ka i) W G -> (G mod 4<=2)%N.
Proof.
 intros (_ & _ & _ & H). unfold Eh in H. cbn [hv] in H.
 destruct (Ew4 W) as (b & M).
 pose proof (N.mod_lt G 4 ltac:(lia)) as B.
 pose proof (N.div_mod G 4 ltac:(lia)) as D.
 apply (f_equal Z.of_N) in D. rewrite N2Z.inj_add,N2Z.inj_mul in D.
 change (Z.of_N 4) with 4%Z in D. lia.
Qed.
Theorem arrive ka i W G : 3<=ka -> S i<=i0K ka -> Rep (fourth ka i) W G ->
 exists X k, length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
  forall l n r, cfgS (fourth ka i) W l n
    ([S0]^^(N.to_nat G) *> trainR (dts (P0K ka)) (Db *> r)) -[tm]->*
  cfgR l (3*k+n) (regP [0] X) (tc t1 *> r).
Proof.
 intros H J P. pose proof (gap_even _ _ _ _ P) as M.
 destruct P as (Nw & L & _ & E). unfold Eh in E. cbn [hv] in E.
 destruct (start4 ka i H J) as (Q & R & (_ & F) & _).
 assert (D:(Ew W-Z.of_N G=delta ka i)%Z) by (unfold delta;lia).
 pose proof (p4_Lp (P0K ka)) as T.
 unfold backI,left3,PbK in F. rewrite base_scale in F.
 destruct (AnyE_dts2 (P0K ka) (Ew W-Z.of_N G)%Z G 0%Z M ltac:(lia)
     ltac:(rewrite <-p4_eq;lia)) as (HA & HB & HC).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN (P0K ka)) _ _ Nw HA)
     as (Y & j & LY & EY & A). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro K;rewrite K in LY;cbn in LY;(clear - L LY Q T;lia)) HC ltac:(clear - EY HB T;lia))
     as (X & k & LX & EX & B).
 exists X,(k+j). split;[unfold PbK in *;(clear - L LX LY;lia)|].
 split;[unfold arriveV; rewrite EX,EY,D;reflexivity|].
 intros l n r. rewrite <- dts_dtsN.
 eapply evstep_trans;[exact (A l n (Db *> r))|].
 replace (3*(k+j)+n) with (3*k+(3*j+n)) by (clear;lia). apply B.
Qed.
End lin3e205_arrival.

Module lin3e205_pair.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e17_any lin3e82_word
 lin3e196_born lin3c3_marker lin3e51_wake lin3e93_sweep lin3e205_turn lin3e205_collision lin3e204_marker lin3e205_fall lin3e205_four lin3e205_arrival.
Definition gap4 ka i u c := Z.to_nat (spent (P0K ka) (g3 ka i u c)).
Definition arrival4 ka i u c X n l r :=
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^(gap4 ka i u c) *> mk6 *> r).
Theorem pair ka i u : 3<=ka -> S i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r.
Proof.
 intros H J U.
 destruct (collision ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 intros l r. eapply progress_evstep_trans;[apply C|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity.
Qed.
Definition residual m (irr:bool) L :=
 let i:=if irr then 1 else 0 in
 resN L (List.map (lin3e78_old.chk (S m+2)) (seq (i+4) (cntA m irr-4))).
Lemma next m (irr:bool) L u r :
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 lin3w_wipe.CHr (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2)))) [2;u] [Tp] r =
 input ka (S (S i)) u (residual m irr L) r.
Proof.
 intros ka i. unfold residual,input. fold i ka.
 assert (M:4<=cntA m irr) by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m),irr;lia).
 replace (cntA m irr-2) with (S (S (cntA m irr-4))) by lia.
 replace (i+4) with (S (S (S (S i)))) by lia. reflexivity.
Qed.
End lin3e205_pair.

Module lin3e208_gaps.
Import lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap lin3e196_spill lin3e197_turn lin3e197_bounds lin3e93_sweep lin3e205_turn
 lin3e205_collision lin3e38_lvk lin3e205_fall lin3e204_end lin3e205_pair.
Lemma before_train ka i u c :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 (11<=Z.of_nat (gap4 ka i u c)<=1000*p4 (S (P0K ka)))%Z.
Proof.
 intros H J C [D B].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) D)) as A.
 pose proof (fresh_bounds ka i H ltac:(lia)) as F.
 assert (U: (10*p4 (S (P0K ka))-4<=Z.of_nat (g3 ka i u c)<=60*p4 (S (P0K ka)))%Z).
 { unfold g3. unfold slack,costE in *. lia. }
 pose proof (PZ ka H). pose proof (lZ ka H).
 destruct (W0_facts (P0K ka) ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (cw0_le (P0K ka) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (first_scale (P0K ka) ltac:(lia)) as K. unfold gap1 in K.
 unfold gap4,spent,gdead. lia.
Qed.
Definition beyondDb ka i x y := Z.to_nat (gdead (S (PbK ka)) (endI ka i x y)).
End lin3e208_gaps.

Module lin3e209_supply.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e196_short lin3e197_turn lin3e93_sweep lin3e204_marker lin3e204_room lin3e38_lvk
 lin3e204_end lin3e208_marker lin3e116_abs lin3e208_gaps lin3e203_ret.
Definition tsize p := 3+(S p+S (2*p+3)).
Definition payDb p := 32*(S p+S (2*p+3))+72.
Definition markV p I := (64*trv (S p) (I1of (shift0 I) p)+152)%Z.
Lemma grown p I : 10<=p -> (1000*p4 (S p)<=I)%Z ->
 (12*Z.of_nat (tsize p) + Z.of_nat (payDb p) <= markV p I)%Z.
Proof.
 intros H A. unfold markV,tsize,payDb.
 pose proof (trv_closed (S p) (I1of (shift0 I) p)) as T.
 replace (16^Z.of_nat (S p))%Z with (4^Z.of_nat (S p)*4^Z.of_nat (S p))%Z in T
  by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as B.
 rewrite p4_eq in A.
 set (z:=(4^Z.of_nat (S p))%Z) in *.
 assert (K:(z<=I1of (shift0 I) p)%Z).
 { unfold I1of,shift0. rewrite (p4S (S p)). fold z. destruct (Nat.even (bres I));lia. }
 pose proof (Z.mul_le_mono_nonneg_l z _ z ltac:(lia) K). pose proof (Z.mul_nonneg_nonneg z z ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma supply ka i x y :
 3<=ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka)) <= Z.of_nat y)%Z ->
 (power (tsize (P0K ka)) + Z.of_nat (payDb (P0K ka)) <= Z.of_nat (beyondDb ka i x y))%Z.
Proof.
 intros H A B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (PbK ka)) as L.
 pose proof (lin3e38_lvk.p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as T. rewrite <-p4_eq in T.
 unfold beyondDb,gdead,endI,postI,backI.
 replace (S (PbK ka)-1) with (PbK ka) by lia. rewrite base_scale.
 assert (Q: (16*p4 (S (PbK ka)) <= power (tsize (P0K ka)))%Z).
 { replace (16*p4 (S (PbK ka)))%Z with (p4 (S (S (S (PbK ka))))) by (rewrite !base_scale;lia).
   rewrite p4_eq. unfold power,tsize,PbK. apply Z.pow_le_mono_r;lia. }
 unfold PbK,payDb in *. lia.
Qed.
End lin3e209_supply.

Module lin3e210_pair.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e17_law lin3c3_marker lin3e197_turn
 lin3e93_sweep lin3e205_turn lin3e38_lvk lin3e203_ret lin3e209_supply lin3e36_resK lin3e89_arr lin3e89_pop.
Lemma low_room ka nn a : 3<=ka -> fitsK ka nn -> a+2<=nn ->
 (roomK ka a + 2 <= 10 * lin3e93_sweep.p4 (S (P0K ka)))%Z.
Proof.
 intros K F A.
 destruct (pair_facts ka nn a K F A) as (_ & _ & _ & _ & _ & M & _).
 pose proof (fZ_pow ka K) as E. unfold fZ in E.
 replace (P0K ka+2) with (S (S (P0K ka))) in E by lia.
 rewrite <-p4_eq,base_scale in E.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (lin3e17_law.LpN_Z (P0K ka)) as D. rewrite <-p4_eq in D.
 unfold KzK,dZK,pZ in M. unfold roomK,pZ. lia.
Qed.
Lemma large_token p v : 10<=p -> (lin3e93_sweep.p4 (S (tsize p))<=Z.of_nat v)%Z ->
 (10*lin3e93_sweep.p4 (S p) + power (2*p+3) <= Z.of_nat v)%Z.
Proof.
 intros H B. eapply Z.le_trans;[|exact B]. unfold power,tsize. rewrite !p4_eq.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S p)) (Z.of_nat (2*p+3+3)) ltac:(lia) ltac:(lia)) as D.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (S (2*p+3+3)))) (Z.of_nat (S (3+(S p+S (2*p+3))))) ltac:(lia) ltac:(lia)) as T.
 rewrite (p4S (S (2*p+3+3))), (p4S (2*p+3+3)) in T. pose proof (p4pos (S p)). lia.
Qed.
Definition gapNext ka a v := Z.to_nat (Z.of_nat v-2-roomK ka a).
Definition atNext ka a v l r :=
 cfgR l (Z.to_nat (nA ka a)) (lin3k_phi.enc (phiO (2*P0K ka+3) (Z.to_nat (sA ka a))))
   (tc t1 *> [S0]^^(gapNext ka a v) *> mk6 *> r).
Theorem next_pair ka nn a v :
 3<=ka -> fitsK ka nn -> a+2<=nn ->
 (lin3e93_sweep.p4 (S (tsize (P0K ka)))<=Z.of_nat v)%Z ->
 (power (2*P0K ka+3)<=Z.of_nat (gapNext ka a v))%Z /\
 forall l r, input ka (i0K ka + a) v l r -[tm]->+ atNext ka a v l r.
Proof.
 intros K F A V.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (low_room ka nn a K F A) as T.
 pose proof (large_token (P0K ka) v ltac:(lia) V) as U.
 pose proof (p4_Lp (P0K ka)) as L.
 pose proof (p4pos (2*P0K ka+3+3)) as M. unfold power in *.
 split; [unfold gapNext;lia|].
 intros l r. unfold input,atNext.
 apply (pop_arr ka nn a l [2;v] [Tp] r (v-2) (gapNext ka a v) (mk6 *> r) K F A).
 - repeat constructor;lia.
 - reflexivity.
 - apply peel. lia.
 - unfold gapNext; lia.
Qed.
End lin3e210_pair.

Module lin3e212_place.
Import lin3r_rules lin3k_phi lin3e35_kap lin3e36_res lin3e17_val lin3e17_law lin3c3_marker lin3e12_place lin3e38_lvk lin3e203_ret lin3e209_supply
 lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e89_climb lin3e115_entry lin3e211_gate lin3e212_merge lin3e83_law lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma place_cost ka a : (3<=ka)%nat ->
 C0K ka a + 4100 <= power (2*P0K ka+3).
Proof.
 intro H. pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (P0K ka+2) ltac:(lia)) as T.
 rewrite <- (fZ_pow ka H) in T.
 assert (L:-fZ ka<=KzK ka a) by (unfold KzK,gZ,dZK,pZ;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) ltac:(lia) L) as M.
 rewrite Z.mul_opp_r in M.
 assert (S1:fZ ka * fZ ka=4^Z.of_nat (2*P0K ka+4)).
 { rewrite (fZ_pow ka H),<-Z.pow_add_r by lia. f_equal. lia. }
 assert (S2:power (2*P0K ka+3) = 16*(fZ ka*fZ ka)).
 { unfold power. rewrite S1. change 16 with (4^2). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (F:fZ ka<=fZ ka*fZ ka).
 { replace (fZ ka) with (fZ ka*1) at 1 by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 pose proof (lin3e17_law.LpN_Z (PK ka)) as K.
 replace (S (PK ka)) with (2*P0K ka+3)%nat in K by (unfold PK;lia).
 assert (E:4^Z.of_nat (2*P0K ka+3)<=4^Z.of_nat (2*P0K ka+4)) by (apply Z.pow_le_mono_r;lia).
 unfold C0K,bA15,pZ. lia.
Qed.
Definition tailgap ka a v := Z.to_nat (Z.of_nat v - 2 - roomK ka a - C0K ka a).
Definition unitA ka a v l R :=
 walkS l [Z.to_N (tok1 ka (i0K ka+a))] (N.of_nat (6*Lp (PK ka)+2))
  (trainS (PK ka) (N.of_nat (tailgap ka a v)) (mk6 *> R)).
Theorem place ka nn a v :
 (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 EntryOKb ka a = true ->
 p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))) ->
 (4100<=tailgap ka a v<=v)%nat /\
 forall l R, atNext ka a v l R -[tm]->+ unitA ka a v l R.
Proof.
 intros H J A B [V U].
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (low_room ka nn a H J A).
 pose proof (large_token (P0K ka) v ltac:(lia) V).
 pose proof (place_cost ka a H) as M.
 destruct (expenses _ _ B) as [E D].
 assert (F:4100<=Z.of_nat v-2-roomK ka a-C0K ka a) by lia.
 split; [unfold tailgap;lia|].
 intros l R. destruct (arr_vals ka nn a H J A) as (s & n & Es & En & W & P & T).
 assert (G:Z.of_nat (gapNext ka a v)=Z.of_nat v-2-roomK ka a).
 { unfold gapNext. unfold EntryOKb in B. rewrite !Bool.andb_true_iff,!Z.leb_le in B.
   assert (0<=C0K ka a) by tauto. lia. }
 assert (C:Z.of_nat (gapNext ka a v)=C0K ka a+Z.of_nat (tailgap ka a v)) by (unfold tailgap;lia).
 assert (L:placeB (PK ka) s (N.of_nat (gapNext ka a v)) = Some (N.of_nat (tailgap ka a v))).
 { apply placeB_K;[exact H|exact W|]. unfold C0K in C.
   pose proof (Z.div_mod (bA15 ka a) 15 ltac:(lia)). lia. }
 pose proof (e12_placeB (PK ka) s n _ _ l (mk6 *> R) ltac:(unfold PK;lia) L) as Q.
 rewrite Nat2N.id, dts_train in Q by (unfold PK;lia).
 unfold atNext,unitA,walkS,trainS. rewrite Nat2N.id,Es,En.
 replace (2*P0K ka+3)%nat with (S (PK ka)) by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) by lia.
 cbn [btoks flat_map app].
 replace (N.to_nat (Z.to_N (tok1 ka (i0K ka + a)))) with (6 + 3*N.to_nat s + N.to_nat n)%nat by (rewrite <-T;lia).
 exact Q.
Qed.
End lin3e212_place.

Module lin3e212_short.
Import lin3r_rules lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3b1_jump lin3e136_gap lin3c3_marker lin3s7_blk lin3e197_turn lin3e209_supply
 lin3e36_resK lin3e89_pop lin3e210_pair lin3e115_entry lin3e212_merge lin3e83_law lin3e9_unit lin3e20_zone lin3e35_wok lin3e94_reg lin3e115_e2
 lin3e212_place lin3e92_inv lin3e92_crossz lin3e27_merge lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma next_scale ka : (1<=ka)%nat -> P0K (S ka) = (4*P0K ka+11)%nat.
Proof.
 intro K. unfold P0K,lK. replace (S ka-1)%nat with (S (ka-1)) by lia.
 rewrite LpN_S. lia.
Qed.
Definition avail ka a v := (N.of_nat (tailgap ka a v) - 4)%N.
Definition shortfall ka a v rho n :=
 let P:=PK ka in let r:=remT ka (i6K ka a) 2 in
 (rho < LpN (PEof P))%N /\
 Z.of_N (demand P rho) = lin3e212_merge.debit P r /\
 3*Z.of_N rho + Z.of_N n + 3 = (128 * 4 ^ Z.of_nat P + 1) * r + OGc (S P) (KR P) true /\
 4096 <= Z.of_N (avail ka a v) <= 3*p4 (S (tsize (P0K ka))) /\
 4 ^ Z.of_nat (PEof P) < Z.of_N (demand P rho) /\
 (avail ka a v < demand P rho)%N.
Lemma scales ka : (3<=ka)%nat ->
 3*p4 (S (tsize (P0K ka))) < 4^Z.of_nat (PEof (PK ka)).
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (p4_Lp (tsize (P0K ka))).
 eapply Z.lt_le_trans with (p4 (S (S (tsize (P0K ka))))).
 - rewrite base_scale. lia.
 - rewrite p4_eq. apply Z.pow_le_mono_r;unfold tsize,PEof,PK;lia.
Qed.
Lemma tests ka a : (3<=ka)%nat -> EntryOKb ka a=true ->
 let i:=i6K ka a in
 0<=tok1 ka (i4K ka a)-2-roomK ka (a+2) /\ valOK ka i 2 /\
 capK ka <= tokJ ka i 2 /\ bandT ka i 2 /\ mwB ka a = true.
Proof.
 intros K B i. unfold EntryOKb in B. fold i in B.
 rewrite !Bool.andb_true_iff,!Z.leb_le in B.
 assert (D:vOKs ka i 2=true) by tauto.
 apply vOKs_ok in D.
 split;[tauto|]. split;[exact D|]. split;[tauto|]. split;[|tauto].
 apply (bandR_ok ka K);[lia|unfold expOK,valOK in *;lia|tauto].
Qed.
Definition two_more ka a l :=
 resN l [lin3e78_old.chk ka (i6K ka a); lin3e78_old.chk ka (S (i6K ka a))].
Theorem pair_short ka nn a v l R :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 EntryOKb ka a=true ->
 p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))) ->
 exists rho n, shortfall ka a v rho n /\
 atNext ka a v (two_more ka a l) R -[tm]->+
 merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> R) rho n.
Proof.
 intros K F A B V.
 destruct (place ka nn a v K F ltac:(lia) B V) as (T & Run).
 destruct (tests ka a K B) as (G & D & C & W & M).
 set (X:=Z.to_N (tok1 ka (i4K ka a))).
 set (g:=Z.to_nat (tok1 ka (i4K ka a)-2-roomK ka (a+2))).
 pose proof (tok1_ge ka nn K F a ltac:(lia)) as HX. unfold i4K in X,G,g.
 destruct (reach_merge ka nn K F a l X (mk6 *> R) g (N.of_nat (tailgap ka a v))
  (hK ka) _ A ltac:(unfold X;(clear - HX;lia)) ltac:(unfold X;(clear - HX;lia))
  ltac:(unfold g,X;(clear - G HX;lia)) D C W ltac:(clear - T;lia) eq_refl M) as (rho & n & I & U & E & O & P).
 exists rho,n. split.
 - unfold shortfall. cbv zeta. split;[exact I|]. split;[exact E|]. split;[exact O|].
   pose proof (scales ka K). unfold avail. lia.
 - eapply progress_trans;[exact (Run _ R)|exact P].
Qed.
End lin3e212_short.

Module lin3e212_edge.
Import List lin3e26_step lin3e212_place lin3e92_inv lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge
 lin3e191_boundary lin3e194_cut lin3e212_short lin3e212_merge lin3e35_kap lin3e20_zone lin3e9_inv lin3e83_law lin3e115_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition family ka := FE (PEof (PK ka)) tE.
Definition margin ka a v :=
 (lin3e212_merge.debit (PK ka) (remT ka (i6K ka a) 2) - Z.of_N (avail ka a v))%Z.
Definition target ka a v := (margin ka a v + psi (family ka) 0)%Z.
Definition indexAt ka a v := stopAt (family ka) (target ka a v).
Definition leftAt ka a v := remGap (family ka) (target ka a v).
Definition blocked ka a v :=
 let F:=family ka in let j:=indexAt ka a v in let h:=leftAt ka a v in
 (0<margin ka a v)%Z /\ (1<=j<=maxSN F)%N /\ h<=3 /\
 (N.of_nat h < usedFN F j 1)%N /\
 (Z.of_N (usedFN F j j) - Z.of_nat h = margin ka a v)%Z.
Definition contact ka a v l R rho n :=
 let F:=family ka in let j:=indexAt ka a v in let h:=leftAt ka a v in
 let B:=mass F rho (N.to_nat n) (N.to_nat (avail ka a v)) in
 scene F j (ls l (btoks [Z.to_N (tok1 ka (i6K ka a))])) (B-(cellsFN F j+h)) h R.
Lemma single_limit F j : famOK F -> (1<=j<=maxSN F)%N -> (usedFN F j 1<=4)%N.
Proof.
 intros K [A B]. rewrite <- (N2Nat.id j),maxSN_eq in B.
 pose proof (usedF_le4 F (N.to_nat j) K ltac:(lia) 1 ltac:(lia)) as L.
 pose proof (usedFN_eq F (N.to_nat j) 1) as E. rewrite N2Nat.id in E.
 change (N.of_nat 1) with 1%N in E. lia.
Qed.
Theorem contact_law ka a v rho n : shortfall ka a v rho n ->
 blocked ka a v /\ forall l R,
 merged ka a l (N.of_nat (tailgap ka a v)) R rho n -[tm]->*
 contact ka a v l R rho n.
Proof.
 intros (L & D & O & G & U & H).
 set (F:=family ka). set (b:=N.to_nat (avail ka a v)).
 set (t:=target ka a v). set (j:=indexAt ka a v). set (h:=leftAt ka a v).
 assert (K:famOK F) by (left;reflexivity).
 assert (B:(rho<=maxSN F)%N).
 { change (rho<=LpN (PEof (PK ka))-1)%N. lia. }
 assert (P:(0<margin ka a v)%Z) by (unfold margin;lia).
 assert (E:offset F rho b=t).
 { pose proof (used_psi F rho rho K B (N.le_refl _)) as C. rewrite N.sub_diag in C.
   unfold demand in D. unfold offset,b,t,target,margin. unfold F,family in *. lia. }
 assert (M:(t<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F rho _ K (N.le_refl _) B). unfold offset in E. lia. }
 destruct (exact_stop F t K M) as (A & J & W).
 change (cutoff F j h t) in A. change (j=0 \/ (1<=j /\ N.of_nat h < usedFN F j 1))%N in W.
 change (Z.of_N (usedFN F j j)-Z.of_nat h=deficit F t)%Z in J.
 assert (I:(j<>0)%N).
 { destruct A as (_ & R & _). unfold offset in R. unfold t,target in R.
   unfold F in R. intro Q. rewrite Q in R. lia. }
 destruct W as [W|[W Y]];[contradiction|].
 pose proof (proj1 A) as S1. pose proof (single_limit F j K (conj W S1)).
 split.
 - unfold blocked. cbv zeta. fold F j h. split;[exact P|]. split;[exact (conj W S1)|]. split;[lia|]. split;[exact Y|].
   rewrite J. unfold deficit,t,target,F. ring.
 - intros l R. unfold contact. cbv zeta. fold F j h b.
   exact (land F j h t rho (N.to_nat n) b _ R _ K A B E eq_refl).
Qed.
End lin3e212_edge.

Module lin3e213_contact.
Import List lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3c3_marker lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round
 lin3s7_blk lin3e107_cfold lin3r19_jump lin3e9_unit lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge.
Definition evenF q := FE q tE.
Definition base q := (psi (evenF q) 0 - bias [] q tE)%Z.
Definition value q d := (d + base q)%Z.
Definition due q j h := (Z.of_N (usedFN (evenF q) j j) - Z.of_nat h)%Z.
Definition atMarker q j h d :=
 (1<=j<=maxSN (evenF q))%N /\
 (N.of_nat h < usedFN (evenF q) j 1)%N /\ due q j h = d.
Lemma base_range q : (-5*Z.of_nat q <= base q <= -2*Z.of_nat q)%Z.
Proof.
 pose proof (cells_fam (FE q tE) 0 (or_introl eq_refl) (N.le_0_l _)) as H.
 change (N.of_nat (cellsFN (FE q tE) 0) =
     baseF (FE q tE) + 0 + cellsW (blkN q 0))%N in H.
 pose proof (cellsW_le (blkN q 0)) as L. rewrite blkN_length in L.
 unfold base,evenF,psi,bias,normal. lia.
Qed.
Lemma expose q j h d : 1<=q -> atMarker q j h d ->
 exists W, Rep (KE,[],q,value q d) W (N.of_nat h) /\
 cl KE [] W = cellsFN (evenF q) j /\
 forall l n r, scene (evenF q) j l n h r = cfgK KE [] W l n ([S0]^^h *> r).
Proof.
 intros Q ([J T] & _ & D).
 assert (B:(j<LpN q)%N) by (change (j<=LpN q-1)%N in T;lia).
 set (W:=blkN q j).
 assert (L:length W=q) by apply blkN_length.
 assert (X:idx W=j) by (unfold idx,W; rewrite valW_blkN by exact B;lia).
 destruct (identify [] q tE W eq_refl (blk_okG _ _ B) L ltac:(lia) (or_introl eq_refl)) as (_ & _ & C & P).
 change (phiFN (evenF q) (idx W)=((2::[])++dg W++[0],tE)) in C.
 change (psi (evenF q) (idx W)=(Ew W+bias [] q tE)%Z) in P.
 rewrite X in C,P.
 pose proof (used_psi (evenF q) j j (or_introl eq_refl) T (N.le_refl _)) as A.
 rewrite N.sub_diag in A.
 exists W. split.
 - split;[intro E;rewrite E in L;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold Eh, value,base. unfold due in D. change (hv []) with 0%Z. lia.
 - split.
   + unfold cellsFN. rewrite C. reflexivity.
   + intros l n r. unfold scene. rewrite C. reflexivity.
Qed.
Definition threshold q d := (d + psi (evenF q) 0)%Z.
Definition atJ q d := stopAt (evenF q) (threshold q d).
Definition atH q d := remGap (evenF q) (threshold q d).
Definition counter q d B := B - (cellsFN (evenF q) (atJ q d) + atH q d).
Definition point q d B l r :=
 scene (evenF q) (atJ q d) l (counter q d B) (atH q d) r.
Definition ready q d B :=
 atMarker q (atJ q d) (atH q d) d /\ atH q d<=3 /\
 mass (evenF q) (atJ q d) (counter q d B) (atH q d)=B.
Theorem canonical q d B W n g l r :
 (0<d)%Z -> data KE [] q (value q d) B W n g ->
 ready q d B /\ packet KE [] W l n g r -[tm]->* point q d B l r.
Proof.
 intros P A.
 destruct (discard KE [] q (value q d) B W n g l r ltac:(discriminate) A)
   as (s & m & b & K & S1 & E & M & R).
 set (F:=evenF q). change (famOK F) in K.
 change (s<=maxSN F)%N in S1. change (mass F s m b=B) in M.
 change (offset F s b=(value q d+bias [] q tE)%Z) in E.
 replace (value q d+bias [] q tE)%Z with (threshold q d) in E by
   (unfold value,base,threshold;ring).
 assert (U:(threshold q d<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) S1). unfold offset in E. lia. }
 destruct (exact_stop _ _ K U) as (C & D & A1).
 set (j:=atJ q d). set (h:=atH q d).
 change (cutoff F j h (threshold q d)) in C.
 change (due q j h=deficit F (threshold q d)) in D.
 change (j=0 \/ (1<=j /\ N.of_nat h<usedFN F j 1))%N in A1.
 replace (deficit F (threshold q d)) with d in D by (unfold deficit,threshold,F;ring).
 split.
 - destruct C as (J & Y & ZC).
   assert (N0:(j<>0)%N).
   { intro Z0. rewrite Z0 in Y. unfold offset,threshold,F in Y. lia. }
   destruct A1 as [H|[H T]];[contradiction|].
   pose proof (single_limit F j K (conj H J)).
   split;[exact (conj (conj H J) (conj T D))|]. split;[unfold h in T;lia|].
   pose proof (cutoff_le F (threshold q d) j h s K (conj J (conj Y ZC)) ltac:(unfold offset in E;lia)).
   unfold counter. fold j h F. unfold mass in M |- *. unfold offset,psi in E,Y. lia.
 - eapply evstep_trans;[exact R|]. exact (land F j h _ s m b l r B K C S1 E M).
Qed.
Import lin3e82_tok.
Definition updated q d g := (4*value q d+4-Z.of_nat g-base (S q))%Z.
Definition carry B g := B+(6+g).
Definition guard q d g :=
 1<=q /\ 28*q+36<=g /\ (4*Z.of_nat q+8<=value q d)%Z /\
 (12*Z.of_nat (S q)<=4*value q d+4-Z.of_nat g)%Z.
Lemma first_mark q I k :
 (4*Z.of_nat q+8<=I)%Z -> 16*q+24<=k ->
 vmk (KE,[],q,I) (N.of_nat k) =
 Some (KE,[],S q,(4*I+4-Z.of_nat k)%Z).
Proof.
 intros A B. unfold vmk,lval. rewrite nat_N_Z. change (hv []) with 0%Z.
 destruct (bres_spec I) as (u & D & T).
 destruct (bres I) as [|[|[|[|t]]]];try lia;
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Theorem cross_mark q j h n d g l r :
 atMarker q j h d -> guard q d g ->
 let B:=carry (mass (evenF q) j n h) g in
 ready (S q) (updated q d g) B /\
 scene (evenF q) j l n h (mk6 *> [S0]^^g *> r) -[tm]->*
 point (S q) (updated q d g) B l r.
Proof.
 intros A (Q & G & U & H) B.
 destruct (expose q j h d Q A) as (W & R & C & E).
 set (k:=16*q+24). set (b:=g-k).
 destruct (vmkC_ok _ _ _ _ _ (first_mark q _ k U (le_n _)) R l n ([S0]^^b *> r))
  as (X & m & t & RX & P & L).
 destruct RX as (NE & LX & _ & V).
 change (Ew X - 0 * 4 ^ Z.of_nat (length X) =
    4*value q d+4-Z.of_nat k+Z.of_N m)%Z in V.
 change (t+cl KE [] X+N.to_nat m=n+cl KE [] W+N.to_nat (N.of_nat h)+(6+N.to_nat (N.of_nat k))) in L.
 rewrite C,!Nat2N.id in L.
 assert (F:k+b=g) by (unfold b,k;lia).
 assert (D:data KE [] (S q) (value (S q) (updated q d g)) B X t (N.to_nat m+b)).
 { split;[exact NE|]. split;[reflexivity|]. split;[exact LX|].
   split;[split;rewrite LX;unfold k in *;lia|]. split.
   - unfold updated,value in *. lia.
   - unfold full,B,carry,mass. lia. }
 assert (Y:(0<updated q d g)%Z) by (pose proof (base_range (S q));unfold updated;lia).
 destruct (canonical _ _ _ _ _ _ l r Y D) as [K J].
 split;[exact K|]. rewrite E. rewrite <- F at 1. rewrite zsplit.
 rewrite !Nat2N.id in P. unfold packet in J. rewrite zsplit in J.
 eapply evstep_trans;[exact P|exact J].
Qed.
End lin3e213_contact.
