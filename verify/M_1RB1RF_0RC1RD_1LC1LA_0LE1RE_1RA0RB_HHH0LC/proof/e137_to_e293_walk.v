(* 26 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e126_to_e133_vlife
 e12_to_e12_place e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e22_aend_to_aend e35_to_e702_origin
 e37_to_e127_toti e50_to_e54_e3end e50_to_e87_run e51_to_z07_low e54_to_e90_res e56_to_e84_odd e63_to_e72_lev e74_to_e91_irr e93_to_e191_boundary e9_to_e16_pi r_to_t_count
 s_frame_to_shed.
From L3 Require lin3e107_cons.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e137_cnt.
Import List lin3e78_old Znumtheory Zpow_facts lin3d27_death lin3e69_seq lin3e35_kap lin3e63_step lin3e72_ind lin3e69_stop lin3e72_join.
Local Open Scope Z_scope.
Definition kL (m : nat) : nat := lin3e63_step.kOf (seqL m).
Lemma pow4_lin (n : nat) : 3 * Z.of_nat n + 1 <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_closed m :
  3 * (2 * Z.of_nat (kL m) + Z.of_nat m + (if Nat.even m then 4 else 5) - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _). assert (Hm : (1 <= S m)%nat) by lia.
  destruct (kOf_par (S m) (seqL m) Hm HN HL) as [Ko Ke].
  pose proof (lev_pa (S m) (seqL m) Hm HN HL) as Pa. pose proof (lev_a4 (S m) (seqL m) Hm HN HL) as A4.
  replace (m + 2)%nat with (S (S m)) by lia. unfold kL.
  destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E). specialize (Ko Ho). lia.
  - assert (He : Nat.even (S m) = true).
    { rewrite Nat.even_succ. unfold Nat.odd. rewrite E. reflexivity. }
    specialize (Ke He). lia.
Qed.
Import lin3k_phi.
Definition cntA (m : nat) (irr : bool) : nat :=
  if Nat.even m then (if irr then kL m - 1 else kL m)%nat else (if irr then kL m else S (kL m)).
(* A regular entrance counts one extra visit at odd m. This leaves just
   the number of complete pairs of levels to add back to the count. *)
Lemma cnt_half m : (cntA m false + m / 2 = 92 * Lp m + 27)%nat.
Proof.
  pose proof (kL_closed m) as K.
  replace (m + 2)%nat with (S (S m)) in K by lia.
  rewrite lin3e17_any.p4S, <-lin3e93_sweep.p4_eq, lin3e136_gap.p4_Lp in K.
  unfold cntA. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. lia.
  - assert (O : Nat.odd m = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh]. lia.
Qed.
Lemma kL_ge m : (23 * m + 100 <= kL m)%nat.
Proof.
  pose proof (cnt_half m). pose proof (lin3e51_blife.Lp_ge m). pose proof (Nat.Div0.mul_div_le m 2).
  unfold cntA in *. destruct (Nat.even m); lia.
Qed.
Lemma irr_less m : cntA m false = S (cntA m true).
Proof. unfold cntA. pose proof (kL_ge m). destruct (Nat.even m); lia. Qed.
Lemma cnt_par m : Nat.even (cntA m false) = Nat.leb 2 (m mod 4).
Proof.
  pose proof (cnt_half m).
  pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  pose proof (Nat.div_mod_eq m 4). pose proof (Nat.mod_upper_bound m 4 ltac:(lia)).
  symmetry. destruct (Nat.even (cntA m false)) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. apply Nat.leb_le. lia.
  - assert (O : Nat.odd (cntA m false) = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh]. apply Nat.leb_gt. lia.
Qed.
Lemma opening_counts : cntA 1 false = 487%nat /\ cntA 2 true = 1957%nat.
Proof.
  pose proof (cnt_half 1) as A. change (cntA 1 false + 0 = 487)%nat in A.
  pose proof (cnt_half 2) as B. change (cntA 2 false + 1 = 1959)%nat in B.
  rewrite irr_less in B. lia.
Qed.
End lin3e137_cnt.

Module lin3e196_spill.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d26_debris lin3d27_death lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap
 lin3e36_res lin3e78_old lin3e137_cnt lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e22_aend lin3e26_step lin3e35_cst lin3e82_word
 lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3s7_blk lin3e36_ar.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma space2 ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  65536 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (Pb_val ka H) as B. pose proof (lK_lin ka H) as L.
  unfold i0K in I.
  pose proof (Nat.Div0.mul_div_le ka 2).
  pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma safe_range l W E A p s :
  21 <= l -> 1 <= E -> 5*A+1=E -> p=23*l+4 ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  64*p+100 <= 4*cz l*W*E - 4*W + 2*s - 8 /\
  64*(4*cz l*W*E - 4*W + 2*s - 8) + 1024*p+1024 <= W*W.
Proof.
  intros Hl He Ha Hp HW Hs. unfold cz in *.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  split; nia.
Qed.
Theorem first_room ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  64*Z.of_nat (P0K ka)+100 <= strength ka i /\
  64*strength ka i + 1024*Z.of_nat (P0K ka)+1024 <= p4 (S (P0K ka)).
Proof.
  intros H I. rewrite p4_eq, (WWZ ka H). unfold strength.
  apply safe_range with (A:=Z.of_N (Ai i)); [exact (lZ ka H)|exact (o_E1 ka i H I)|
   exact (o_AE ka i H I)|exact (PZ ka H)|exact (space2 ka i H I)|exact (o_sZ ka i H)].
Qed.
Local Open Scope nat_scope.
Definition packetK (ch:nat*list ps) := chK (snd ch)++[0;fst ch].
Definition token ka i := fst (lin3e78_old.chk ka i).
Definition bridgeGap ka i :=
 (strength ka i+Z.of_N (GK ka i)+3*Z.of_nat (P0K ka)+11)%Z.
Definition first_price ka i := (strength ka i+3*Z.of_nat (P0K ka)+7)%Z.
Definition farGap ka i := (6*Z.of_nat (Lp (P0K ka))-4-first_price ka i)%Z.
End lin3e196_spill.

Module lin3e357_left.
Import lin3r_round lin3k_phi lin3b1_jump lin3e107_cons.
Local Open Scope nat_scope.
Lemma stk_len ds : kc (lin3k_phi.stk ds)=rl (enc ds).
Proof.
 induction ds as [|a ds IH];[reflexivity|].
 change (kc (lin3k_phi.stk ds++[a+2])=rl (lin3k_phi.dt a++enc ds)). rewrite kc_app,rl_app,IH.
 cbn [kc]. destruct a;[change (rl (lin3k_phi.dt 0)) with 3;lia|]. cbn [lin3k_phi.dt]. rewrite rl_app,rl_rep.
 change (rl [T1]) with 4. lia.
Qed.
End lin3e357_left.

Module lin3e484_packet.
Import lin3k_phi lin3e13_turn lin3b1_jump lin3r20_round lin3e82_word lin3r20_jumpc lin3e21_reg lin3d14_kappa lin3s7_blk lin3e196_spill lin3e136_gap
 lin3e19_head lin3e19_can lin3e19_land lin3e21_pass lin3e107_cons lin3e357_left lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma packet_cells (h n:nat) w : NF w -> (h<=1)%nat ->
 kc (packetK (n,chW h w))=(6*length w+15+N.to_nat (cellsW w)+h+n)%nat.
Proof.
 intros F H. unfold packetK,chK,chD. cbn [snd fst].
 rewrite kc_app,stk_len. unfold chW. rewrite dg_rp by assumption.
 rewrite rl_enc. cbn [length dsum kc]. rewrite !length_app,!dsum_app.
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
 Z.of_nat (kc (packetK (n,chW (N.to_nat h) w)))=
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
 lin3e82_word lin3e36_ar lin3e196_spill lin3s7_blk lin3e107_cons lin3e357_left lin3e89_arr lin3e484_packet
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma signal ka i : (3<=ka)%nat ->
 strength ka i=2*Z.of_N (GK ka i)+6*pZ ka+14.
Proof.
 intro K. unfold strength. rewrite (o_sZ ka i K),(GKZ ka K).
 unfold Gz,pZ. pose proof (PZ ka K). ring_simplify. lia.
Qed.
Theorem generated_width ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 Z.of_nat (kc (packetK (lin3e78_old.chk ka i)))=Z.of_N (GK ka i)+7*pZ ka+21.
Proof.
 intros K J. pose proof (first_room ka i K J) as F.
 pose proof (signal ka i K) as A.
 set (y:=(Cn (P0K ka)-GK ka i)%N).
 assert (E:2*Z.of_N y+strength ka i+8=4*p4 (S (P0K ka))).
 { unfold y,strength. rewrite (o_YZ ka i K J),p4_eq,(WWZ ka K). ring. }
 assert (L:Z.of_N y+6*Z.of_nat (P0K ka)+10<=2*p4 (S (P0K ka)))
  by lia.
 pose proof (count_packet (P0K ka) y (divisible ka i K J) (o_lt ka i K J) L) as C.
 unfold lin3e78_old.chk,nk,Wk,wk,hk,Yk. rewrite (gk_GK ka K 0 i).
 replace (0+i)%nat with i by reflexivity. fold y. rewrite C. unfold pZ in *. lia.
Qed.
Lemma birth_width ka i :
 let W:=fresh ka i in
 (kc (packetK (lin3e78_old.chk ka i))=6*length W+N.to_nat (cellsW W)+8+token ka i)%nat.
Proof.
 intro W. pose proof (lin3k_phi.bridge [] (snd (lin3e78_old.chk ka i)) tE
   (Forall_nil _) (or_introl eq_refl)) as T.
 rewrite (birth ka i) in T. cbn [app addLast] in T. apply roundT_cells in T.
 change (S (rl (enc (chD (snd (lin3e78_old.chk ka i)))))+tlen tE+4=
    rl (regP [] W)+tlen tE+3)%nat in T.
 rewrite rl_regP in T by reflexivity. unfold packetK,chK,token.
 rewrite kc_app,stk_len. cbn [hc] in T. cbn [kc]. lia.
Qed.
Lemma width_bound ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 2*Z.of_nat (kc (packetK (lin3e78_old.chk ka i)))<=p4 (S (P0K ka)).
Proof.
 intros K J. rewrite (generated_width ka i K J).
 pose proof (signal ka i K). pose proof (first_room ka i K J). unfold pZ in *. lia.
Qed.
End lin3e484_width.

Module lin3e196_short.
Import lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e36_ar lin3e196_spill lin3e484_width lin3e89_arr lin3e190_merge
 lin3e93_sweep lin3e78_old lin3e21_res.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma growth ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  16 * strength ka i <= strength ka (S i).
Proof.
  intros H J.
  pose proof (lZ ka H). pose proof (WuZ ka H).
  unfold strength. rewrite (o_sZ ka i H), (o_sZ ka (S i) H), Nat2N.inj_succ, N.pow_succ_r'.
  change (Ai (S i)) with (16*Ai i+3)%N.
  rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold cz. lia.
Qed.
Theorem gap_range ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  12 * Z.of_nat (PbK ka) + 4 <= bridgeGap ka i /\
  4 * bridgeGap ka i + 12 * Z.of_nat (PbK ka) < strength ka (S i).
Proof.
  intros H J. unfold bridgeGap.
  pose proof (growth ka i H J). pose proof (signal ka i H).
  pose proof (first_room ka i H ltac:(lia)). unfold PbK,pZ in *. lia.
Qed.
Definition atV ka i := strength ka (S i) - bridgeGap ka i.
Lemma pre_value ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 atV ka i=29*Z.of_N (GK ka i)+2*dZK ka-3*pZ ka-11.
Proof.
 intros K J. unfold atV,bridgeGap. unfold pZ. rewrite (signal ka i K),(signal ka (S i) K).
 pose proof (gk_GK ka K i 1) as A. cbn [gk] in A. rewrite Nat.add_1_r in A.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold dZK,pZ. lia.
Qed.
Local Open Scope nat_scope.
Definition atB ka i := full KE [] (fresh ka (S i)) (3+token ka (S i)) (Z.to_nat (bridgeGap ka i)).
End lin3e196_short.

Module lin3e204_digits.
Import lin3k_phi lin3d31_child lin3e17_any lin3s7_blk lin3c9_glue lin3s_frame.
Local Open Scope nat_scope.
Definition lastP h := match h with 0=>pC | 1=>pD | 2=>lin3k_phi.pA | _=>pB end.
(* The register sweep gives the stack before the final carry.
   The low two gap bits select that carry and the last pair. *)
Theorem save X h V : ~In pBp X -> h<4 -> (Ew X-Z.of_nat h=V)%Z -> (0<V)%Z ->
 exists W b K, length W=S (length X) /\ Ew W=(4*V+4)%Z /\
    lin3s_frame.psweep [3] (lin3k_phi.enc (dg X++[0]))=Some (2::b::K) /\
    c7toks (keyE h) b ++ K = lin3k_phi.stk (1::dg W).
Proof.
 intros P H D U. destruct (rndc (2<=?h) X) as [[Y o] e] eqn:R.
 destruct (rndc_law _ _ _ _ _ P R) as (M & _ & A & _).
 pose proof (Ew_ub Y) as N. rewrite M in N.
 assert (o=false) by (destruct o,(2<=?h);cbn [b2z] in A;try reflexivity;lia).
 subst o.
 destruct (rndc false X) as [[Z c] f] eqn:F.
 set (S0:=addLast c [1]++dg Z).
 assert (Carry:addLast (2<=?h) S0=1::dg Y).
 { unfold S0. destruct (2<=?h).
   - pose proof (rndc_carry X P) as T. rewrite F,R in T. exact (proj2 T [1]).
   - rewrite F in R. inversion R. reflexivity. }
 assert (NE:S0<>[]) by (apply app_ne,addLast_ne;discriminate).
 destruct (exists_last NE) as (D0 & x & E).
 exists (Y++[lastP h]),(x+2),(lin3k_phi.stk D0).
 split;[rewrite length_app; cbn [length];lia|]. split.
 - rewrite Ew_app. destruct h as [|[|[|[|h]]]];try lia;
   cbn [length Ew lastP edg Nat.leb b2z] in A |- *;
   change (4^Z.of_nat 1)%Z with 4%Z;lia.
 - split.
   + pose proof (lin3e17_word.sweep_register [] X Z c f (Forall_nil _) P F) as T.
     cbn [app] in T. fold S0 in T. rewrite E,!stk_snoc in T.
     unfold lin3s_frame.psweep. rewrite lin3c3_train.bodyA_enc,T. reflexivity.
   + rewrite dg_app. change (c7toks (keyE h) (x+2) ++ lin3k_phi.stk D0 = lin3k_phi.stk ((1::dg Y)++dg [lastP h])).
     rewrite <-Carry,E,addLast_snoc,<-app_assoc.
     unfold lin3k_phi.stk. rewrite map_app,rev_app_distr.
     destruct h as [|[|[|[|h]]]];try lia;reflexivity.
Qed.
End lin3e204_digits.

Module lin3e196_born.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d31_child lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt
 lin3e196_entry lin3e196_balance lin3b1_jump lin3r20_round lin3e35_cst lin3m2_ahalf lin3e196_spill lin3e196_short lin3c2_coll lin3c2_phi lin3c9_glue
 lin3c3_marker lin3t_lang lin3e16_child lin3e17_any lin3e93_sweep lin3e204_digits lin3e197_turn lin3e107_cfold lin3e98_train lin3e82_word lin3e136_gap
 lin3e136_frz lin3e484_width lin3e89_arr.
Local Open Scope nat_scope.
Definition birth_cost p c :=
  dsweep (Vpl (S p)) tE = Some (enc (phiO p (2*Lp p-2)), tE,c).
Lemma initial_charge ka c : 3<=ka -> birth_cost (P0K ka) c -> c=4.
Proof.
 intros K B. pose proof (lin3e21_chk.deb_dsweep _ (lin3e36_deb.debB_K ka K)) as D.
 rewrite (lin3e36_deb.debc_K ka K) in D. unfold birth_cost in B. congruence.
Qed.
Lemma born p : 1 <= p -> exists c, birth_cost p c /\ c <= 4.
Proof.
  intro P. destruct (child7_plain p tE P (or_introl eq_refl)) as [c D].
  exists c. split; [exact D|].
  unfold Vpl, WP in D. rewrite (WP_split p P) in D. cbn [dg pdig app] in D.
  change (1 :: 0 :: dg (blk p (Lp p - 2)) ++ [0]) with ([1;0] ++ dg (blk p (Lp p - 2)) ++ [0]) in D.
  rewrite (dsweep_dig [1;0] _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)) in D.
  destruct (rnd (blk p (Lp p - 2))) as [[v d] e]. destruct e; inversion D; lia.
Qed.
Definition frame W := lin3k_phi.stk (1::dg W).
Lemma frame_safe W : Forall (le 2) (frame W).
Proof. apply lin3e19_head.stk_ge2. Qed.
Definition obstruction p y r := WOv (S p) *> [S0]^^y *> r.
Definition stored q V B p U t c :=
 length U=S q /\ (Ew U=4*V+4)%Z /\ t<=B /\ birth_cost p c /\ c<=4.
(* The raw word reaches the last four positions directly. The stack
   saved by the collision encodes the next word, including its carry. *)
Theorem collision q V B p W G n :
 Rep (KE,[],q,V) W G -> n+cl KE [] W+N.to_nat G=B ->
 (0<V)%Z -> 1<=p ->
 exists U t c, stored q V B p U t c /\
 forall l y r, 4<=y ->
 cfgR l n (chX W) ([S0]^^(N.to_nat G) *> obstruction p y r) -[tm]->+
 launch p (ls l (frame U++[0;3+t])) (y-c) r.
Proof.
 intros (Nw & L & _ & E) M A P. unfold Eh in E. cbn [hv] in E.
 destruct (jumpS [] (Forall_nil _) tE (or_introl eq_refl) W G Nw ltac:(lia))
   as (X & j & LX & EX & N & _ & C & R).
 set (h:=N.to_nat (G mod 4)).
 assert (H:h<4) by (unfold h;lia).
 destruct (save X h V N H ltac:(unfold h;lia) A) as (U & b & K & LU & EU & T & F).
 destruct (born p P) as (c & D & Small).
 exists U,(3*j+n),c. split.
 - rewrite cl_P in M by (discriminate || reflexivity).
   unfold stored. rewrite LU,LX,L. repeat split;auto;lia.
 - intros l y r Y. eapply evstep_progress_trans; [exact (R l n (obstruction p y r))|].
   unfold birth_cost in D. rewrite (Vpl_head _ P) in D.
   pose proof (lin3c2_coll7 (keyE h) l (3*j+n) _ _ _ _ _ _ _ _
     ([S0]^^(y-c) *> r) T D) as Z0.
   rewrite frozen_ls',keyE_T,keyE_g in Z0 by lia.
   unfold frame,obstruction. rewrite <-F,<-app_assoc,WOv_D7,(Vpl_head _ P).
   replace y with (c+(y-c)) at 1 by lia. rewrite zeros_split. exact Z0.
Qed.
Definition opening_data ka i := stored (PbK ka) (atV ka i) (atB ka i) (P0K ka).
Lemma open_second ka i : 3<=ka -> i<=i0K ka ->
 exists U t c, opening_data ka i U t c /\
 forall l y r, 4<=y ->
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
   ([S0]^^(Z.to_nat (bridgeGap ka i)) *> obstruction (P0K ka) y r) -[tm]->+
 launch (P0K ka) (ls l (frame U++[0;3+t])) (y-c) r.
Proof.
 intros H I. destruct (fresh_E ka (S i) H ltac:(lia)) as [L E].
 destruct (gap_range ka i H I) as [A C].
 set (g:=Z.to_nat (bridgeGap ka i)).
 rewrite <- (Nat2N.id g). unfold opening_data.
 apply (collision _ _ _ _ _ (N.of_nat g)).
 - split;[intro J;rewrite J in L;cbn in L;unfold PbK in L;lia|].
   split;[exact L|]. split;[reflexivity|]. unfold Eh,atV,g. cbn [hv]. lia.
 - rewrite Nat2N.id. reflexivity.
 - unfold atV. lia.
 - unfold P0K. lia.
Qed.
(* Freezing the first packet leaves exactly the blank bridge charged to
   the second packet. At this width the last word contributes precisely q cells. *)
Lemma spill ka i G l K r :
 3<=ka -> i<=i0K ka -> (p4 (S (P0K ka))<=G)%Z ->
 cfgR (ls l K) (3+token ka i) (chX (fresh ka i)) ([S0]^^(Z.to_nat G) *> r) -[tm]->+
 lin3w_wipe.CHr l K (repeat Tp (S (4+Z.to_nat (bridgeGap ka i))))
   (obstruction (P0K ka) (Z.to_nat (G-first_price ka i)) r).
Proof.
 intros H I Bound. destruct (fresh_E ka i H ltac:(lia)) as [L E].
 destruct (first_room ka i H ltac:(lia)) as [A B].
 set (q:=PbK ka) in *. set (V:=(strength ka i-G)%Z).
 assert (Q:2<=q) by (unfold q,PbK,P0K;lia).
 assert (R:Rep (KE,[],q,V) (fresh ka i) (N.of_nat (Z.to_nat G))).
 { split;[intro J;rewrite J in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh,V. cbn [hv]. lia. }
 assert (Price:gfrz q V=(G-first_price ka i)%Z).
 { pose proof (kap1_PbK ka H) as T. unfold kapG in T. fold (PbK ka) q in T.
   unfold gfrz,cwx. rewrite <-blkN_eq. replace (N.of_nat (Lp q-1)) with (LpN q-1)%N by
     (rewrite LpN_eq;lia). rewrite T. unfold V,q,PbK,first_price. lia. }
 destruct (freeze KE q V _ _ Q R ltac:(unfold V,q,PbK;lia)
   ltac:(rewrite Price;unfold first_price;lia)
   l K (3+token ka i) r) as (x & Run & Cost).
 rewrite Nat2N.id,Price in Run. cbn [freeze_tape isV kT tc] in Run.
 replace (q-1) with (P0K ka) in Run by (unfold q,PbK;lia).
 rewrite <-lin3e58_eb.wov_fzB in Run by (unfold P0K;lia).
 unfold obstruction,WOv. rewrite Str_app_assoc,<-rs_flat.
 replace (S (4+Z.to_nat (bridgeGap ka i))) with x;[exact Run|].
 pose proof (generated_width ka i H ltac:(lia)) as Width. rewrite birth_width,L in Width.
 rewrite cl_P,L in Cost by (discriminate || reflexivity). cbn [hc kT tlen tc length tofs] in Cost.
 unfold bridgeGap,V,q,PbK,pZ in *. lia.
Qed.
(* The first return leaves a train, later returns a marker.
   Both expose four zeros and a gap G before that continuation. *)
Theorem open_pair ka i : 3<=ka -> i<=i0K ka ->
 exists U t c, opening_data ka i U t c /\
 forall l K W R G r, Forall (le 2) K -> lin3w_wipe.startsPO' W=true ->
 (p4 (S (P0K ka))<=G)%Z ->
 rs (tl0 (lin3w_episodes.fw K W)) R = [S0]^^4 *> [S0]^^(Z.to_nat G) *> r ->
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) K W R -[tm]->+
 launch (P0K ka) (ls l (frame U++[0;3+t])) (Z.to_nat (G-first_price ka i)-c) r.
Proof.
 intros H I. destruct (open_second ka i H I) as (U & t & c & D & C).
 exists U,t,c. split;[exact D|]. intros l K W R G r HK HW Bound Rear.
 eapply evstep_progress_trans;[apply (chunk_walk (resL l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))))
   (token ka i) (snd (lin3e78_old.chk ka i)) K W R HK HW)|].
 rewrite Rear. eapply progress_trans; [apply thaw;apply birth|].
 eapply progress_trans;[apply (spill ka i G _ _ r H I Bound)|].
 eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) []
   (repeat Tp (S (4+Z.to_nat (bridgeGap ka i)))) _ (Forall_nil _) eq_refl)|].
 change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
 rewrite zeros_split. eapply progress_trans; [apply thaw;apply birth|].
 apply C. pose proof (first_room ka i H ltac:(lia)). unfold first_price. lia.
Qed.
End lin3e196_born.

Module lin3e197_bounds.
Import lin3k_phi lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e136_gap lin3m2_ahalf
 lin3e36_ar lin3e196_spill lin3e93_sweep lin3e197_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_scale p : (1<=p)%nat -> 2*Z.of_nat (gap1 p) = p4 (S p)-4.
Proof.
  destruct p; [lia|]. intros _. unfold gap1. replace (S p-1)%nat with p by lia.
  rewrite base_scale, p4_Lp. lia.
Qed.
Definition left_gap ka i c := (Z.to_nat (farGap ka i) - c)%nat.
Theorem enabled ka i c : (3<=ka)%nat -> (i<=S (i0K ka))%nat -> (c<=4)%nat ->
  permit (P0K ka) (left_gap ka i c).
Proof.
  intros H I C.
  pose proof (first_room ka i H I) as B.
  pose proof (PZ ka H). pose proof (lZ ka H).
  assert (P : (2<=P0K ka)%nat) by lia.
  pose proof (first_scale _ ltac:(exact (Nat.le_trans _ _ _ (le_S _ _ (le_n 1)) P))) as J.
  pose proof (p4_Lp (P0K ka)) as A.
  pose proof (cw0_le (P0K ka) ltac:(lia)) as T.
  destruct (W0_facts (P0K ka) ltac:(lia)) as (_ & _ & _ & _ & _ & E).
  unfold permit, afterI, surplus, left_gap, farGap, first_price.
  unfold PbK in *. repeat split; lia.
Qed.
Lemma shrink_info p G : permit p G ->
  (N.of_nat (shrink p G) mod 4 = 2)%N /\
  Ew (W0 p) - Z.of_nat (shrink p G) = afterI p G /\
  4 ^ Z.of_nat (p-1) + 12*Z.of_nat (p+(p-1)+2) <= afterI p G.
Proof.
 intros (P & _ & L & U). pose proof (first_scale p ltac:(lia)) as D.
 pose proof (p4S p) as T. rewrite <- !p4_eq in T.
 pose proof (p4S (p-1)) as M. replace (S (p-1)) with p in M by lia. rewrite <-p4_eq in M.
 destruct (Ew4 (W0 p)) as [x H].
 unfold shrink,afterI in *. split;[|split;lia].
 apply N2Z.inj. rewrite N2Z.inj_mod,nat_N_Z.
 change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. lia.
Qed.
End lin3e197_bounds.

Module lin3e197_dash.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d31_child lin3d31_death lin3e196_entry lin3e17_any lin3e82_word lin3e107_cfold
 lin3e136_gap lin3e17_val lin3e98_train lin3e107_cons lin3c3_marker lin3e51_wake lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e48_abse lin3b1_jump lin3e26_step.
Local Open Scope nat_scope.
Definition afterE p G := (16*absI (afterI p G) (dtsN (p-1))+16)%Z.
Definition wide p := 2*p+1.
Lemma train_cost hs : N.of_nat (tlenN hs) = (6 * N.of_nat (length hs) + lin3e48_abse.sumN hs)%N.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [tlenN length lin3e48_abse.sumN]. lia. Qed.
Lemma all_train p : dgaps p ++ [6] = dts (S p).
Proof. induction p; [reflexivity|]. cbn [dgaps app]. rewrite IHp. reflexivity. Qed.
Lemma first_train p r : 2 <= p -> trainD (p-1) r =
  mk6 *> [S0]^^(gap1 p) *> trainR (dts (p-1)) r.
Proof.
  intro P. unfold trainD. rewrite all_train. reflexivity.
Qed.
(* The cell count of the old word cancels against its reading. *)
Definition span p G :=
  4*p+17+tlenN (dtsN (p-1))+Z.to_nat (p4 (S p)-afterI p G).
Definition out_spec p G X n := length X = wide p /\ Ew X = afterE p G /\
  n + cl K1 [0] X = span p G.
Definition drop_spec p G x :=
  x + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Theorem child_path p G : permit p G ->
 exists X n, out_spec p G X n /\
 forall l r, exists x, drop_spec p G x /\
  launch p l G (trainD (p-1) (DdE *> r)) -[tm]->+
  cfgR (ls l [2;x]) n (regP [0] X) (tc t1 *> r).
Proof.
 intro H. pose proof (proj1 H) as P.
 destruct (shrink_info _ _ H) as (M & E & U).
 destruct (W0_facts p ltac:(lia)) as (_ & L & N & R & _ & V).
 set (g:=N.of_nat (shrink p G)) in *.
 destruct (db_train [0] (W0 p) g (p-1) eq_refl N ltac:(rewrite M; clear; lia) ltac:(unfold g; lia))
   as (X & k & LX & EX & Cost & Q).
 exists X,(3*k+2). split.
 - split;[unfold wide;lia|]. split.
   + unfold afterE. rewrite EX. unfold g. rewrite nat_N_Z,E. reflexivity.
   + pose proof (train_cost (dtsN (p-1))) as T. rewrite dtsN_length in T.
     unfold span. rewrite cl_P by (discriminate || reflexivity). cbn [hc kT tlen tc length].
     unfold g in Cost. lia.
 - intros l r. rewrite first_train by exact P.
   destruct (one_descent p G H l (trainR (dts (p-1)) (DdE *> r))) as (x & T & D).
   exists x. split;[exact D|]. eapply progress_evstep_trans;[exact T|].
   unfold launch. rewrite R. unfold g in Q. rewrite Nat2N.id in Q. exact (Q (ls l [2;x]) 2 r).
Qed.
Lemma drop_range p G x : permit p G -> drop_spec p G x -> G <= x /\ (Z.of_nat x <= Z.of_nat G + Z.of_nat (gap1 p)+4)%Z.
Proof.
 intros (P & B & L & U) H.
 pose proof (lift_cost p ltac:(lia)) as T.
 pose proof (W0_facts p ltac:(lia)) as (_ & J & _).
 pose proof (high p ltac:(lia)) as (M & _).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 unfold drop_spec, shrink, afterI in H. unfold afterI in U.
 rewrite !cl_P in H by (try discriminate; reflexivity). cbn [hc] in H.
 pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia) (Lp p-2) ltac:(lia)) as F. fold (upcost p) in F. lia.
Qed.
End lin3e197_dash.

Module lin3e197_span.
Import lin3e203_ret List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e137_cnt lin3e82_word lin3e136_gap lin3e196_born lin3e98_train lin3c3_marker lin3e197_turn lin3e197_bounds lin3e197_dash lin3e12_place
 lin3c9_glue lin3e93_sweep lin3e107_cfold lin3e17_any.
Local Open Scope nat_scope.
Definition leave m (irr:bool) L gd R U n x Z j :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  let l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))) in
  let parent := ls l (frame U++[0;3+n]) in
  cfgR (ls parent [2;x]) j (regP [0] Z) (tc t1 *> [S0]^^gd *> R).
Definition opening_result ka i U n c x Z j :=
  let p := P0K ka in let G := left_gap ka i c in
  opening_data ka i U n c /\ drop_spec p G x /\ out_spec p G Z j.
Lemma wide_floor p G : permit p G ->
  (12*Z.of_nat (wide p) <= afterE p G)%Z.
Proof.
  intro H. destruct (shrink_info _ _ H) as (_ & _ & U).
  pose proof (absI_dts_lower (p-1) (afterI p G) ltac:(lia)).
  unfold afterE,wide. destruct H. lia.
Qed.
Definition exitToken e E X n :=
 (Z.of_nat (n + cl K1 [0%nat] X) + E + p4 (S e) - 4*Z.of_nat e - 4)%Z.
Definition toll p G := exitCost (wide p) (afterE p G).
Definition top_exit p G :=
 (Z.of_nat (span p G) + afterE p G + p4 (S (wide p)) - 4*Z.of_nat (wide p) - 4)%Z.
Definition behind q g r :=
  [S0]^^(6*Lp (q-1)) *> trainR (dtr (q-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Theorem paid_descent e E X g :
 2<=e -> length X=e -> Ew X=E ->
 (12*Z.of_nat e<=E)%Z -> (exitCost e E<=Z.of_nat g)%Z ->
 forall l n r, exists y,
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^g *> r) -[tm]->+
   lin3w_wipe.CHr l [2;y] [Tp] (behind e (Z.to_nat (Z.of_nat g-exitCost e E)) r) /\
 Z.of_nat y=exitToken e E X n /\ (p4 (S e)+2<=Z.of_nat y)%Z.
Proof.
 intros Q L V F H l n r.
 assert (T:Rep (K1,[0],e,E) X 0%N).
 { split;[intro J;rewrite J in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. unfold Eh. cbn [hv]. lia. }
 destruct (lin3e136_ev.settle K1 e E X 0%N g Q T F H l n r) as (y & Y & B & R).
 exists y. rewrite Nat.add_0_r in Y. exact (conj R (conj Y B)).
Qed.
Lemma large_drop p G x : permit p G -> drop_spec p G x -> 2<=x.
Proof.
 intros M D. pose proof (proj1 (drop_range p G x M D)).
 destruct M as (P & B & _). pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)). lia.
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
  intros H (L & E & N) D T U. pose proof (large_drop _ _ _ H D) as B.
  destruct (paid_descent (wide p) (afterE p G) Z gd ltac:(destruct H;unfold wide;lia) L E (wide_floor _ _ H) U
    (ls (ls l (A ++ [0;np])) [2;x]) j r) as (y & R & Y & Lo).
  pose proof (p4_Lp (wide p)).
  exists y. split;[unfold top_exit;rewrite <-N;exact Y|].
  eapply progress_evstep_trans; [exact R|].
  pose proof (lin3w_wipe.resume_parent l np A [2;y;2;x] [Tp]
    (behind (wide p) (Z.to_nat (Z.of_nat gd - toll p G)) r)
    ltac:(repeat constructor;lia) T eq_refl) as W.
  unfold lin3w_wipe.CHr in *. rewrite lin3c9_glue.ls_app in W. exact W.
Qed.
End lin3e197_span.

Module lin3e204_body.
Import lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3e17_any lin3c3_marker lin3d14_kappa lin3e93_sweep lin3d0_closure lin3e197_span
 lin3e204_digits lin3e90_inv lin3e90_run lin3e90_pair lin3e126_dv.
Local Open Scope nat_scope.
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
Local Open Scope nat_scope.
Definition postI I y := (4*I+4-Z.of_nat (y-2))%Z.
Definition restE z I r :=
 [S0]^^(6*Lp (z-1)) *> trainR (dts (z-1)) (Db *> [S0]^^(Z.to_nat (gdead z I)) *> mk6 *> r).
Lemma post_split y r : 3<=y -> postY y r = [S0]^^(y-2) *> mk6 *> r.
Proof.
 intro H. unfold postY. replace (y-2) with (S (y-3)) by lia.
 cbn [tl0 repeat app]. rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
End lin3e204_marker.

Module lin3e204_room.
Import lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e136_gap lin3e196_short lin3e197_turn
 lin3e197_bounds lin3e197_dash lin3e93_sweep lin3e204_body lin3e196_spill.
Local Open Scope nat_scope.
Definition debit q := 4*(cap q+1)+32*q+8.
Lemma exp_room p : 10<=p -> (Z.of_nat (debit (S p))+10 <= p4 (S p))%Z.
Proof.
 intro E. induction p as [|p I] ; [lia|].
 destruct (Nat.eq_dec (S p) 10) as [H|H].
 - rewrite H. vm_compute. discriminate.
 - specialize (I ltac:(lia)). rewrite base_scale.
   unfold debit,cap in *. nia.
Qed.
Definition backI q V x := (p4 (S q)-2-2*V-Z.of_nat x)%Z.
Theorem room ka i c x : 3<=ka -> i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z.
Proof.
 intros H I C D q V.
 pose proof (enabled _ i c H ltac:(lia) C) as M.
 destruct (drop_range _ _ _ M D) as [X Y].
 destruct M as (A & B & J & _).
 pose proof (gap_range _ _ H I) as T. pose proof (first_room ka (S i) H ltac:(lia)) as U.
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
Local Open Scope nat_scope.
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

Module lin3e205_turn.
Import List lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3w_episodes lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry
 lin3e196_balance lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3e196_spill lin3c3_marker lin3t_lang lin3e196_born lin3e197_turn.
Local Open Scope nat_scope.
Definition input ka i u l r :=
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) [2;u] [Tp] r.
Definition wipe_to ka i u l r dst :=
 forall Ktop W0 r0, Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ktop W0)) r0=[S0]^^(u-2) *> mk6 *> r ->
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) Ktop W0 r0 -[tm]->+ dst.
Lemma bare_rear ka i u l r dst : 3<=u -> wipe_to ka i u l r dst -> input ka i u l r -[tm]->+ dst.
Proof. intros U W. apply W;[repeat constructor;lia|reflexivity|rewrite lin3s3_ret.returned_fw;reflexivity]. Qed.
Lemma start_big ka u : (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z -> 3<=u.
Proof. intro D. unfold PbK in D. rewrite !base_scale in D. pose proof (p4_Lp (P0K ka)). lia. Qed.
End lin3e205_turn.

Module lin3e205_fall.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_episodes lin3d0_closure lin3d25_comp lin3d25_train lin3d27_death lin3d31_death lin3d31_child
 lin3e17_any lin3e136_gap lin3e51_wake lin3e197_turn lin3e197_bounds lin3e197_dash lin3e93_sweep lin3e196_born.
Local Open Scope nat_scope.
(* Both returns expose the same train ahead of the restored parent. *)
Theorem child_train p W t G g :
 2<=p -> Z.of_nat g=(Z.of_nat G-Uout p-Kd p)%Z ->
 forall l r, cfgR (ls l (frame W++[0;t])) 2 (enc (phiO p (2*Lp p-2))) ([S0]^^G *> r) -[tm]->+
 cfgR l t (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^g *> r)).
Proof.
 intros P H l r.
 destruct (child_resume p l (frame W) t G r P (frame_safe _) ltac:(lia)) as (k & C & R).
 unfold frame in R. rewrite lin3e19_head.wfold_stk,all_train in R.
 replace (S (p-1)) with p in R by lia. replace g with k by lia. exact R.
Qed.
End lin3e205_fall.

Module lin3e204_normal.
Import List lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d31_death lin3e17_any lin3e82_word lin3e17_val lin3e51_wake
 lin3e98_train lin3e48_abse lin3e93_hd0 lin3e204_body lin3e204_room lin3e93_sweep lin3e107_cfold lin3e107_cons lin3e136_gap.
Local Open Scope nat_scope.
Lemma resume_word q V U t I :
 1<=q -> length U=S q -> (Ew U=4*V+4)%Z -> (0<V)%Z ->
 debit q<=t -> (I=p4 (S q)-4-2*V-Z.of_nat t)%Z -> (0<I)%Z ->
 exists W G k, Rep (KE,[0],q,I) W G /\
 3*k+cl KE [0] W+N.to_nat G<=9*S q+5+t /\
 forall l n r, cfgR l n (enc (2::dg U)) ([S0]^^t *> r) -[tm]->*
 cfgK KE [0] W l (3*k+n) ([S0]^^(N.to_nat G) *> r).
Proof.
 intros Q L E P D F H. unfold debit in D.
 destruct (lin3e204_body.stats _ _ _ L E P) as (InvU & Pot & Len & VU).
 destruct (finish2c tE _ _ _ (or_introl eq_refl) InvU Pot Len Q ltac:(lia))
   as (a & W & k & c & Ha & _ & _ & LW & EW & C & R).
 pose proof (Ew_ub W) as B. rewrite LW,<-p4_eq in B. rewrite <-p4_eq in EW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EW by lia;lia).
 subst a. set (G:=N.of_nat (t-c)).
 assert (Run: forall l n r, cfgR l n (enc (2::dg U)) ([S0]^^t *> r) -[tm]->*
   cfgR l (3*k+n) (regP [0] W) ([S0]^^(N.to_nat G) *> r)).
 { intros l n r. unfold G. rewrite Nat2N.id. replace t with (c+(t-c)) at 1 by lia.
   rewrite zeros_add. exact (R l n _). }
 exists W,G,k. split.
 - split; [intro Z; rewrite Z in LW; cbn in LW; lia|]. split; [exact LW|]. split; [reflexivity|].
   unfold Eh,G. cbn [hv]. pose proof (p4S q) as T. rewrite <- !p4_eq in T. lia.
 - split; [|exact Run].
   pose proof (conserve_R _ _ _ _ _ _ (fun l r => Run l 0 r)) as Width.
   rewrite !len_p1 in Width. change (cl KE [0] W) with (rl (regP [0] W)+0).
   change (2::dg U) with ([2]++dg U) in Width. rewrite enc_app,rl_app,rl_dg in Width.
   change (rl (enc [2])) with 5 in Width. pose proof (lin3e35_cst.cellsW_le U). lia.
Qed.
Lemma read_saved q p V U I :
 1<=q -> length U=S q -> (Ew U=4*V+4)%Z -> (0<V)%Z ->
 debit q<=6*Lp p -> (I=p4 (S q)-4-2*V-Z.of_nat (6*Lp p))%Z -> (p4 p<=I)%Z ->
 exists X k, length X=q+p+2 /\ (Ew X=16*absI I (dtsN p)+16)%Z /\
 3*k+cl K1 [0] X<=9*S q+19+6*Lp p+tlenN (dtsN p) /\
 forall l n r, cfgR l n (enc (2::dg U)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l (3*k+n) (regP [0] X) (tc t1 *> r).
Proof.
 intros Q L E P D F H. rewrite p4_eq in H. pose proof (p4pos p).
 destruct (resume_word q V U _ I Q L E P D F ltac:(lia)) as (W & G & a & (Nw & LW & _ & EW) & A & R).
 unfold Eh in EW. cbn [hv] in EW. rewrite Z.sub_0_r in EW.
 assert (M:(G mod 4<=2)%N).
 { destruct (Ew4 W) as [b Hb]. apply N2Z.inj_le. rewrite N2Z.inj_mod.
   rewrite p4_eq,p4S in F. change (Z.of_N 4) with 4%Z. change (Z.of_N 2) with 2%Z. lia. }
 destruct (db_train [0] W G p eq_refl Nw M ltac:(lia)) as (X & k & LX & EX & C & B).
 exists X,(k+a). split;[lia|]. split;[rewrite EX; replace (Ew W-Z.of_N G)%Z with I by lia; reflexivity|].
 split.
 { pose proof (lin3e197_dash.train_cost (dtsN p)) as T. rewrite dtsN_length in T.
   rewrite cl_P in A |- * by (discriminate || reflexivity). cbn [hc kT tlen tc length] in A |- *. lia. }
 intros l n r. eapply evstep_trans;[apply R|].
 replace (3*(k+a)+n) with (3*k+(3*a+n)) by lia. exact (B l _ r).
Qed.
End lin3e204_normal.

Module lin3e205_four.
Import lin3e17_any lin3k_phi lin3e35_kap lin3e36_res lin3e136_gap lin3e196_short lin3e197_turn lin3e197_bounds lin3e204_room lin3e93_sweep lin3e196_spill.
Local Open Scope nat_scope.
Lemma start4 ka i :
 3<=ka -> i<=i0K ka ->
 let p:=P0K ka in let q:=PbK ka in let V:=atV ka i in
 let I:=(2*p4 (S p)-2-2*V)%Z in
 1<=q /\ debit q<=6*Lp p /\ (0<V /\ p4 p<=I)%Z /\
 (I=p4 (S q)-4-2*V-Z.of_nat (6*Lp p))%Z.
Proof.
 intros A B p q V I. pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_room ka (S i) A ltac:(lia)). pose proof (gap_range _ _ A B).
 pose proof (p4_Lp (P0K ka)). pose proof (base_scale (P0K ka)).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)).
 unfold I,V,p,q,atV,PbK. repeat split;lia.
Qed.
End lin3e205_four.

Module lin3e205_arrival.
Import List lin3r_rules lin3t_round lin3d25_train lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e136_gap lin3e196_short lin3e17_val lin3e51_wake
 lin3e197_turn lin3e93_sweep lin3e204_room lin3e50_btrain lin3e205_fall lin3e205_four lin3e98_train lin3e48_abse.
Local Open Scope nat_scope.
Definition delta ka i := (2*p4 (S (P0K ka))-2-2*atV ka i)%Z.
Definition arriveV ka i := (16*absI (delta ka i) (dtsN (P0K ka))+16)%Z.
End lin3e205_arrival.

Module lin3e205_pair.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e17_any
 lin3e82_word lin3e196_born lin3c3_marker lin3e51_wake lin3e93_sweep lin3e205_turn lin3e204_marker lin3e205_fall lin3e205_four
 lin3e205_arrival lin3e204_normal lin3b1_jump lin3e136_gap lin3e197_bounds lin3e197_turn lin3e196_spill lin3e196_balance lin3e35_cst
 lin3d25_window lin3d25_comp lin3d27_death.
Local Open Scope nat_scope.
(* A pair spends the first overflow and one child descent.
   Their terms in the length P0K cancel. *)
Definition offsetE ka i :=
 (-strength ka i-14-8*Z.of_nat (Lp (P0K ka)))%Z.
Definition gap4 ka i u := Z.to_nat (Z.of_nat u+offsetE ka i).
Lemma offset_bounds ka i : 3<=ka -> i<=S (i0K ka) ->
 (-3*p4 (S (P0K ka))<=offsetE ka i<=0)%Z.
Proof.
 intros H J. pose proof (first_room ka i H ltac:(lia)).
 pose proof (p4_Lp (P0K ka)). unfold offsetE. lia.
Qed.
Lemma pair_price ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 Z.of_nat (gap4 ka i u)=
 (Z.of_nat (Z.to_nat (Z.of_nat u-6-first_price ka i)-4)-Uout (P0K ka)-Kd (P0K ka))%Z.
Proof.
 intros H J D. unfold PbK in D. rewrite !base_scale in D.
 rewrite <-UoN_eq,<-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,
   (UoP0_K ka H),(KdP0_K ka H),LpN_eq. unfold first_price.
 pose proof (first_room ka i H ltac:(lia)). pose proof (p4_Lp (P0K ka)).
 unfold gap4,offsetE. lia.
Qed.
Definition arrival4 ka i u X n l r :=
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^(gap4 ka i u) *> mk6 *> r).
Theorem pair_wipe ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n, length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, wipe_to ka i u l r (arrival4 ka i u X n l r).
Proof.
 intros H J U.
 destruct (open_pair ka i H J) as (W & j & c & (LW & EW & _ & Cost & _) & C).
 apply (initial_charge ka c H) in Cost. subst c.
 destruct (start4 ka i H J) as (Q & D & (A & V) & Eq).
 pose proof (PZ ka H). pose proof (lZ ka H).
 destruct (read_saved _ _ _ _ _ Q LW EW A D Eq V) as (X & k & L & EX & _ & R).
 exists X,(3*k+(3+j)).
 split; [unfold PbK in L;lia|]. split;[exact EX|].
 intros l r K W0 r0 HK HW HR.
 pose proof (pair_price ka i u H J U) as Price.
 unfold PbK in U. rewrite !base_scale in U. pose proof (p4_Lp (P0K ka)).
 eapply progress_trans.
 - apply (C l K W0 r0 (Z.of_nat u-6)%Z (mk6 *> r) HK HW ltac:(lia)).
   rewrite HR. replace (u-2) with (4+Z.to_nat (Z.of_nat u-6)) by lia. apply lin3t_lang.zeros_split.
 - eapply progress_evstep_trans;[exact (child_train (P0K ka) W (3+j) _ _ ltac:(lia) Price l (mk6 *> r))|].
   exact (R l (3+j) ([S0]^^(gap4 ka i u) *> mk6 *> r)).
Qed.
Theorem pair ka i u : 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n, length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u X n l r.
Proof.
 intros H J U. destruct (pair_wipe ka i u H J U) as (X & n & L & E & P).
 exists X,n. repeat (split;[assumption|]). intros l r. exact (bare_rear ka i u l r _ (start_big ka u U) (P l r)).
Qed.
Lemma first_four ka : 4<=ka -> 4<=i0K ka.
Proof.
 intro K. unfold i0K. pose proof (Nat.div_le_mono 4 ka 2 ltac:(lia) K) as M.
 change (4/2) with 2 in M. lia.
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
 lin3e38_lvk lin3e205_fall lin3e204_end lin3e205_pair.
Local Open Scope nat_scope.
Lemma before_train ka i u :
 3<=ka -> i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 (11<=Z.of_nat (gap4 ka i u)<=1000*p4 (S (P0K ka)))%Z.
Proof.
 intros H J [D B]. pose proof (offset_bounds ka i H ltac:(lia)).
 unfold PbK in D. rewrite !base_scale in D.
 pose proof (p4_Lp (P0K ka)). unfold gap4. lia.
Qed.
Definition beyondDb ka i x y := Z.to_nat (gdead (S (PbK ka)) (endI ka i x y)).
End lin3e208_gaps.

Module lin3e209_supply.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e196_short lin3e197_turn lin3e93_sweep lin3e204_marker lin3e204_room lin3e38_lvk
 lin3e204_end lin3e208_marker lin3e116_abs lin3e208_gaps lin3e203_ret.
Local Open Scope nat_scope.
Definition tsize p := 3+(S p+S (2*p+3)).
Definition payDb p := 32*(S p+S (2*p+3))+72.
Definition markV p I := (64*trv (S p) (I1of (shift0 I) p)+152)%Z.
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

Module lin3e208_value.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e17_val lin3e197_turn lin3e93_sweep lin3e204_room lin3e38_lvk lin3e205_fall lin3e205_four
 lin3e48_abse lin3e205_arrival lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e91_irr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma amplification p V : (10<=p)%nat -> p4 p <= V ->
  2000 * p4 (S p) <= 16 * absI V (dtsN p) + 16.
Proof.
 intros H A. rewrite absI_aff,dtsN_length. pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite !p4_eq in *. rewrite p4S.
 assert (B:4^Z.of_nat 10 <= 4^Z.of_nat p) by (apply Z.pow_le_mono_r;lia).
 change (4^Z.of_nat 10) with 1048576 in B.
 revert A D B. generalize (4^Z.of_nat p) (absI 0 (dtsN p)). clear.
 intros z b A D B. pose proof (Z.mul_le_mono_nonneg_l z V z ltac:(lia) A).
 pose proof (Z.mul_le_mono_nonneg_l 1048576 z z ltac:(lia) B). lia.
Qed.
Lemma high_value ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 2000*p4 (S (P0K ka)) <= arriveV ka i.
Proof.
 intros H J. destruct (start4 ka i H J) as (_ & _ & (_ & F) & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (P0K ka)).
 unfold arriveV. apply amplification; [lia|].
 exact F.
Qed.
Lemma easy_train p (I:Z) (g:N) :
 (10<=p)%nat -> 1000*p4 (S p) <= I -> I + 11 <= p4 (S (2*p+3)) ->
 32 * Z.of_nat (S p + S (2*p+3)) + 72 <= Z.of_N g ->
 vobj (K1,[0%nat],(2*p+3)%nat,I) (OT (dtsN (S (S p))) g) =
   Some (KV,[0%nat],(3 + (S p + S (2*p+3)))%nat,64 * trv (S p) (I1of (shift0 I) p) + 152 - Z.of_N g).
Proof.
 intros H A B G.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as T.
 rewrite p4_eq in A.
 apply absorb_T;[apply all_first;try lia;rewrite p4S;lia| |exact G].
 unfold I1of,shift0. rewrite p4_eq,(p4S (S p)).
 destruct (Nat.even (bres I)); lia.
Qed.
End lin3e208_value.

Module lin3e356_width.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3d27_death lin3e13_turn lin3e16_res lin3e78_old lin3b1_jump lin3e82_word
 lin3e107_cfold lin3c3_marker lin3e205_pair lin3e107_cons lin3e205_turn lin3e93_sweep
 lin3e196_spill lin3e484_width lin3e35_kap lin3e36_res.
Local Open Scope nat_scope.
Definition pair_width ka i :=
 kc (packetK (lin3e78_old.chk ka i))+kc (packetK (lin3e78_old.chk ka (S i))).
Lemma early_width ka i : 3<=ka -> i<=i0K ka ->
 (Z.of_nat (pair_width ka i)<=p4 (S (P0K ka)))%Z.
Proof.
 intros H I. unfold pair_width. pose proof (width_bound ka i H ltac:(lia)).
 pose proof (width_bound ka (S i) H ltac:(lia)). lia.
Qed.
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
Lemma arrival_width ka i u X n :
 (forall l r, input ka i u l r -[tm]->+ arrival4 ka i u X n l r) ->
 n+cl K1 [0] X+gap4 ka i u+3=u+pair_width ka i.
Proof.
 intro A.
 set (K:=[2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))).
 set (B:=tc t1++[S0]^^(gap4 ka i u)++mk6).
 assert (R:forall l r,
  lin3t_round.CHr l K [Tp] ([] *> r) -[tm]->*
  lin3t_round.CHr l [0;n] (regP [0] X) (B *> r)).
 { intros l r. unfold K,B. rewrite !Str_app_assoc. apply progress_evstep.
   specialize (A l r). rewrite unpack_pair in A. exact A. }
 apply conserve_CHr in R. unfold K,B in R.
 rewrite !kc_app,!length_app,!len_p1 in R.
 change (rl [Tp]) with 1 in R. change (length mk6) with 6 in R.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [kc length] in R. lia.
Qed.
End lin3e356_width.

Module lin3e293_walk.
Import lin3c3_marker lin3e197_span.
Definition afterWord (o:bool) e :=
 if o then lin3e52_even.fzV e 0inf
 else mk6 *> lin3e197_span.behind e 0 0inf.
End lin3e293_walk.
