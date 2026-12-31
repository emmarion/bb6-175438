(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen d18_to_d26_hand e108_to_xv8_fall e17_to_e54_endl e50_to_e54_e3end e50_to_e87_run
 e54_to_e90_res e93_to_e191_boundary r_to_t_count e0_to_e0_fastphi e131_to_f79_base e126_to_e402_gate c1_to_s8_bor r2_to_r6_sym lin3e93_sweep.
From L3 Require lin3e35_kap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e136_gap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3s7_blk lin3e15_psi lin3e82_word lin3e88_law
 lin3c1_entry lin3e51_blife lin3e51_wake lin3e93_sweep lin3e107_cfold.
Lemma p4_Lp q : p4 (S q) = (3 * Z.of_nat (Lp q) + 1)%Z.
Proof. rewrite p4_eq. pose proof (lin3z04_blk.pow_L q) as E. rewrite LpN_eq in E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow in E. lia. Qed.
(* Removing the head always adds 5*4^q to the represented value.
   The single gap below is what remains after writing the fresh word. *)
Definition bk q := (5*p4 q - Ew (wFresh (q-1)))%Z.
Lemma back_cost q : 2<=q ->
  bk q=(p4 (S q)+2*Z.of_nat q+8+Z.of_N (cellsW (wFresh (q-1))))%Z.
Proof.
  intro H. destruct (fresh_word (q-1) ltac:(lia)) as (_ & _ & _ & _ & _ & E).
  replace (S (q-1)) with q in E by lia. unfold bk. rewrite !p4_eq, p4S. lia.
Qed.
Lemma head_price q h rho : h<=1 ->
  (3*Z.of_nat (sof q h rho) + Z.of_nat h*p4 (S q) =
   3*Z.of_nat rho + p4 (S q) + 2 + Z.of_nat h)%Z.
Proof. intro H. rewrite p4_Lp. unfold sof. destruct h as [|[|h]];[| |lia];cbn [Nat.eqb];lia. Qed.
Lemma kT_ok k : kT k = tE \/ kT k = t1.
Proof. destruct k; cbn; auto. Qed.
Lemma cfgK_P k Hd W l n r : k <> KV -> cfgK k Hd W l n r = cfgR l n (regP Hd W) (tc (kT k) *> r).
Proof. intro Hk. destruct k; [reflexivity|reflexivity|congruence]. Qed.
Lemma cl_P k Hd W : k <> KV -> hok Hd = true -> cl k Hd W = 6 * length W + N.to_nat (cellsW W) + 8 + hc Hd + tlen (kT k).
Proof. intros Hk HH. unfold cl. destruct k; [| |congruence]; cbn [isV kT rin tin]; rewrite (rl_regP Hd W HH); reflexivity. Qed.
Definition tofs (k : kd) : Z := match k with KE => (-3)%Z | K1 => (-4)%Z | KV => 1%Z end.
(* The offset is the only part of the length depending on the carrier. *)
Lemma cl_offset k Hd W : hok Hd=true -> W<>[] ->
  (Z.of_nat (cl k Hd W) + tofs k =
   6*Z.of_nat (length W) + Z.of_N (cellsW W) + 5 + Z.of_nat (hc Hd))%Z.
Proof.
  intros A N. destruct k;cbn [tofs].
  - rewrite cl_P by (discriminate || assumption). cbn [tlen tc kT length]. lia.
  - rewrite cl_P by (discriminate || assumption). cbn [tlen tc kT length]. lia.
  - unfold cl. cbn [isV rin tin]. rewrite (rl_regV Hd W A N). lia.
Qed.

(* The normalized digit count is needed only through its block index.
   Its cell count cancels against the counter paid in normalization. *)
Lemma canon_gap k Hd q Iv W G : Rep (k,Hd,q,Iv) W G ->
  (12*Z.of_nat q<=Iv+Z.of_N G+hv Hd*p4 (S q))%Z ->
  (Iv+hv Hd*p4 (S q)<=0)%Z ->
  forall l n r, exists rho j g, rho<Lp q /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
      cfgK k Hd (blk q rho) l j ([S0]^^g *> r) /\
    j+cl k Hd (blk q rho)+g=n+cl k Hd W+N.to_nat G /\
    (Z.of_nat (j+3*rho+5+hc Hd)=Z.of_nat (n+cl k Hd W)+Iv+Z.of_N G+
     hv Hd*p4 (S q)-4*Z.of_nat q+tofs k)%Z.
Proof.
  intros (NE & L & H & E) Low Paid l n r. unfold Eh in E. rewrite L,<-p4_eq in E.
  destruct (norm_run (isV k) (kT k) Hd W H (inOK_k k W NE) NE ltac:(lia))
    as (Y & t & c & OK & LY & EY & C & T & Run).
  destruct (okG_blk Y OK) as (F & Limit & Code). rewrite LY,L in Limit,Code. rewrite LpN_eq in Limit.
  pose proof (idx3 Y F) as Index.
  pose proof (cl_offset k Hd W H NE).
  pose proof (cl_offset k Hd Y H ltac:(intro Z;subst Y;destruct W;[contradiction|discriminate])).
  assert (Go : forall l r, cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd Y l (3*t+n) ([S0]^^(N.to_nat G-c) *> r)).
  { intros l0 r0. replace (N.to_nat G) with (c+(N.to_nat G-c)) at 1 by lia. rewrite zeros_add. exact (Run l0 n _). }
  pose proof (conserve_K _ _ _ _ _ _ _ _ _ _ Go) as Cost. rewrite !lin3e107_cons.len_p1 in Cost.
  exists (N.to_nat (idx Y)),(3*t+n),(N.to_nat G-c). split;[lia|].
  rewrite <-blkN_eq,N2Nat.id,Code. split;[|split;lia].
  exact (Go l r).
Qed.

Definition carrier k := ladder (isV k) (kT k).
Definition freshR k p := encF (carrier k p) (2*Lp p-2).

Lemma sof_le q h rho : rho < Lp q -> sof q h rho <= 2 * Lp q.
Proof. unfold sof. destruct (h =? 0); lia. Qed.
Lemma codes_sof q h rho : h <= 1 -> rho < Lp q -> phiO q (sof q h rho) = (2 :: [h]) ++ dg (blk q rho) ++ [0] /\
  phiVO q (sof q h rho) = (vbody [h] (blk q rho), vtail (blk q rho)).
Proof.
  intros Hh Hr. unfold phiVO. rewrite phiO_hw, odd_codes by assumption. split; reflexivity.
Qed.
Lemma fresh_code k p : 1<=p ->
  freshR k p=(rin (isV k) [0] (wFresh p),tin (isV k) (kT k) (wFresh p)).
Proof.
  intro H. pose proof (Lp_ge5 p H). destruct (codes_sof p 0 (Lp p-3) ltac:(lia) ltac:(lia)) as [A B]. rewrite <- top_blk in A,B.
  unfold sof in A,B. cbn [Nat.eqb] in A,B. replace (Lp p-3+Lp p+1) with (2*Lp p-2) in A,B by lia.
  unfold freshR,carrier,ladder,encF. destruct (isV k);cbn [phiF];rewrite ?A,?B;reflexivity.
Qed.

(* The length balance specifies the outgoing gap for both encodings. *)
Lemma drop_word k h p rho l n G g r :
  1<=p -> h<=1 -> rho<Lp (S p) ->
  let Z:=blk (S p) rho in let s:=sof (S p) h rho in
  G+cl k [h] Z=3*s+12+cl k [0] (wFresh p)+g ->
  cfgK k [h] Z l n ([S0]^^G *> r) -[tm]->*
  cfgK k [0] (wFresh p) (ls l [2;6+3*s+n]) 2 ([S0]^^g *> r).
Proof.
  intros Hp Hh Hi Z s E. set (F:=carrier k (S p)).
  assert (A:encF F s=(rin (isV k) [h] Z,tin (isV k) (kT k) Z)).
  { destruct (codes_sof (S p) h rho Hh Hi) as [O V].
    unfold F,carrier,ladder,encF,s. destruct (isV k);cbn [phiF];rewrite ?O,?V;reflexivity. }
  pose proof (fresh_code k p Hp) as B. unfold freshR in B.
  pose proof (drop_level (isV k) (kT k) p s n G g l r (kT_ok k) (fun _ => Hp)
    (sof_le _ _ _ Hi)) as D.
  cbv zeta in D. unfold on_level,cellsF,entry in D. fold (carrier k p) (carrier k (S p)) F in D.
  rewrite A,B in D. apply D. exact E.
Qed.
Theorem backoff k h q Iv W G : 2 <= q -> Rep (k, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z ->
  (Iv + bk q <= 0)%Z ->
  let G' := Z.to_nat (- (Iv + bk q)) in
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k [0] (wFresh (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl k [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + tofs k)%Z /\
    (X + 4) + 2 + cl k [0] (wFresh (q - 1)) + G' = n + cl k [h] W + N.to_nat G.
Proof.
  intros Hq HR HL HB G' l n r.
  pose proof HR as (_ & _ & Hh & _). cbn [hok] in Hh. apply Nat.leb_le in Hh.
  unfold G'. rewrite (back_cost q Hq) in HB |- *.
  assert (Paid:(Iv+hv [h]*p4 (S q)<=0)%Z).
  { pose proof (p4_Lp q). cbn [hv]. destruct h as [|[|h]];lia. }
  destruct (canon_gap k [h] q Iv W G HR HL Paid l n r) as (rho & j & g & Lim & R & C & Price).
  set (p:=q-1) in *. assert (Hp:1<=p) by (unfold p;lia). assert (Eq:S p=q) by (unfold p;lia).
  destruct (fresh_word p Hp) as (_ & _ & N & L & _).
  pose proof (cl_offset k [0] (wFresh p) eq_refl N) as Fresh. rewrite L in Fresh.
  cbn [hc hv] in Price,Fresh. pose proof (head_price q h rho Hh).
  exists (6+3*sof q h rho+j). split;[|split;lia].
  eapply evstep_trans;[exact R|]. rewrite <- Eq in Lim |- *.
  apply drop_word;[exact Hp|exact Hh|exact Lim|]. rewrite Eq. lia.
Qed.
Definition gdead (q : nat) (Iv : Z) : Z := (- Iv - p4 (S q) - 8 * Z.of_nat (Lp (q - 1)) - 8)%Z.
Lemma fresh_cells p : 1 <= p -> (Z.of_N (cellsW (wFresh p)) <= 3 * Z.of_nat p)%Z.
Proof. intro Hp. destruct (fresh_word p Hp) as (_ & _ & _ & HL & _). pose proof (lin3s9_fresh.cellsW_le (wFresh p)) as H. rewrite HL in H. lia. Qed.
Lemma UKg_fresh p : 1 <= p -> (lin3e108_end.UKg p = 8 * Z.of_nat (Lp p) - 2 * Z.of_nat p - 2 - Z.of_N (cellsW (wFresh p)))%Z.
Proof.
  intro Hp. rewrite (lin3e108_end.UKg_gen p Hp), LpN_eq. unfold lin3e9_inv.kap, wFresh. lia.
Qed.

Lemma closing_gap p : 1<=p ->
  Z.of_nat (Bgap p)=lin3e108_end.UKg p.
Proof.
  intro H.
  destruct (fresh_word p H) as (A & _ & _ & L & _).
  pose proof (Bgap_eq p) as E. unfold clO in E. rewrite A in E.
  change (Bgap p + rl (regP [0] (wFresh p)) = 8*Lp p+4*p+9) in E.
  rewrite rl_regP, L in E by reflexivity.
  rewrite (UKg_fresh p H). cbn [hc] in E. lia.
Qed.

Lemma at_closing k h q Iv W G : 2<=q -> Rep (k,[h],q,Iv) W G ->
  (12*Z.of_nat q<=Iv+Z.of_N G+Z.of_nat h*p4 (S q))%Z -> (0<=gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    cfgR (ls l [2;X]) 2 (fst (freshR k (q-1)))
      (tc (snd (freshR k (q-1))) *> [S0]^^(Bgap (q-1)+Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X=Z.of_nat (n+cl k [h] W)+Iv+Z.of_N G+p4 (S q)-4*Z.of_nat q+tofs k)%Z.
Proof.
  intros Q R L D l n r.
  pose proof (back_cost q Q) as E. pose proof (closing_gap (q-1) ltac:(lia)) as B.
  rewrite UKg_fresh in B by lia.
  assert (F:(-(Iv+bk q)=Z.of_nat (Bgap (q-1))+gdead q Iv)%Z)
    by (unfold gdead;lia).
  destruct (backoff k h q Iv W G Q R L ltac:(lia) l n r) as (X & Run & P & _).
  exists X. split;[|exact P]. rewrite F in Run. rewrite Z2Nat.inj_add, Nat2Z.id in Run by lia.
  rewrite fresh_code by lia. exact Run.
Qed.
Import lin3d28_dd.
(* After closing, every carrier has the same two counters and prefix.
   Only the train behind the prefix depends on the carrier. *)
Definition endBy k := match k with KE => Short | K1 => Long | KV => Wide end.

Lemma close k P g lb r : 1<=P ->
  cfgR lb 2 (fst (freshR k P)) (tc (snd (freshR k P)) *> [S0]^^(Bgap P+g) *> r) -[tm]->*
  lb {{C}}> [S1;S0] *> [S0]^^(S (6*Lp P)) *> train (endBy k) P g r.
Proof.
  intro HP. eapply evstep_trans;[exact (progress_evstep _ _ _ (dies (isV k) (kT k) P (kT_ok k) (fun _ => HP) lb g r))|].
  replace (endBy k) with (endW (isV k) (kT k)) by (destruct k;reflexivity).
  exact (result_run _ _ _ _ lb (result_dies (isV k) (kT k) P _ (fun _ => HP))).
Qed.

Theorem death k h q Iv W G : 2<=q -> Rep (k,[h],q,Iv) W G ->
  (12*Z.of_nat q<=Iv+Z.of_N G+Z.of_nat h*p4 (S q))%Z -> (0<=gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    ls l [2;X] {{C}}> [S1;S0] *> [S0]^^(S (6*Lp (q-1))) *>
      train (endBy k) (q-1) (Z.to_nat (gdead q Iv)) r /\
    (Z.of_nat X=Z.of_nat (n+cl k [h] W)+Iv+Z.of_N G+p4 (S q)-4*Z.of_nat q+tofs k)%Z.
Proof.
  intros Q R L D l n r.
  destruct (at_closing k h q Iv W G Q R L D l n r) as (X & Run & E).
  exists X. split;[|exact E].
  (* The incoming base ends with two zeros. The outgoing counter ends with one. *)
  apply evstep_progress;[|unfold cfgK,cfgR,CHr,base;discriminate].
  eapply evstep_trans;[exact Run|].
  apply close. lia.
Qed.
End lin3e136_gap.

Module lin3e203_ret.
Import lin3k_phi lin3e51_wake lin3e93_sweep.
Definition power q := (4^Z.of_nat (q+3))%Z.
Definition exitCost q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition remains q V g := Z.to_nat (Z.of_nat g-exitCost q V).
End lin3e203_ret.

Module lin3e136_frz.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e82_word lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even
 lin3e136_gap.
Definition cwx (q : nat) : Z := Z.of_N (cellsW (blk q (Lp q - 1))).
Lemma cwx_kap q : cwx q = Z.of_N (lin3e35_kap.kapG 1 q).
Proof. unfold cwx. rewrite <- (top_blk 1). reflexivity. Qed.
Lemma cwx_ub q : (0 <= cwx q <= 3 * Z.of_nat q)%Z.
Proof. unfold cwx. pose proof (lin3s9_fresh.cellsW_le (blk q (Lp q - 1))) as H. rewrite blk_len in H. lia. Qed.
Definition gfrz (q : nat) (Iv : Z) : Z := (- Iv - 2 * Z.of_nat q - 4 - cwx q)%Z.
Definition freeze_tape k q r :=
  if isV k then fzV q r else fzB (q-1) (tc (kT k) *> r).
(* What a register of kind k and size p+2 leaves at its end. With h head digits it dies and leaves a train, with none it
   stops and leaves a frozen word. A register that wakes that word finds the train of the same kind in it. *)
Definition leftBy k h p r :=
  match h with 0 => freeze_tape k (S (S p)) r | _ => lin3d25_train.train (endBy k) (S (S p)) 0 r end.
(* The word that a stopped register of kind j leaves is a register at its first index. *)
Lemma left_word j p : exists Y U, encF (carrier j (S p)) (2*Lp (S p)-1)=(Tp::T1::Y,U) /\
 forall r, leftBy j 0 p r=[S1]^^7 *> rs (T1::Y) (tc U *> r).
Proof.
 destruct j.
 - exists (fzr (S p)),tE. split;[exact (f_equal2 pair (eq_sym (fzr_eq (S p))) eq_refl)|reflexivity].
 - exists (fzr (S p)),t1. split;[exact (f_equal2 pair (eq_sym (fzr_eq (S p))) eq_refl)|reflexivity].
 - destruct (lin3c1_entry.open_word None (S p) 0 [] ltac:(lia) (Nat.le_0_l 1)) as (Y & U & E & R).
   rewrite !Nat.sub_0_r in E,R. exists Y,U. split;[exact E|].
   intro r. change (leftBy KV 0 p) with (lin3e52_even.fzV (S (S p))). unfold lin3e52_even.fzV.
   rewrite (f_equal fst R : lin3e52_even.fzVw (S (S p))=T1::Y),(f_equal snd R : vtail (blk (S (S p)) (Lp (S (S p))-1))=U). reflexivity.
Qed.
(* The head count of a register KE with h head digits when it has crossed a train or a word and has the kind k. *)
Definition exitHead h k := match k with K1=>1-h | _=>h end.
Definition freeze_count k (x:Z) :=
  if isV k then x else (x-4-Z.of_nat (tlen (kT k)))%Z.
(* Overflow changes the first digit of the last word from two to three,
   adding exactly one cell. The rest of the register is left untouched. *)
Theorem freeze k q Iv W G : (if isV k then 1 else 2)<=q -> Rep (k,[],q,Iv) W G ->
  (12*Z.of_nat q<=Iv+Z.of_N G)%Z -> (0<=gfrz q Iv)%Z ->
  forall l K n r, exists X,
    cfgK k [] W (ls l K) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    lin3t_round.CHr l K (repeat Tp X) (freeze_tape k q ([S0]^^(Z.to_nat (gfrz q Iv)) *> r)) /\
    (Z.of_nat X=Z.of_nat (n+cl k [] W)+Iv+Z.of_N G-4*Z.of_nat q+tofs k-1)%Z.
Proof.
  intros Bound HR HL Hg l K n r.
  assert (Hq:1<=q) by (destruct (isV k);lia).
  destruct (canon_gap k [] q Iv W G HR ltac:(cbn [hv];lia)
    ltac:(cbn [hv];unfold gfrz,cwx in Hg;lia) (ls l K) n r)
    as (rho & j & b & Lim & Run & Len & Price).
  cbn [hv hc] in Price. set (Z:=blk q rho) in *.
  set (F:=if isV k then FVE q else FE q (kT k)).
  assert (HF:famOK F) by (unfold F;destruct (isV k);[exact Hq|exact (kT_ok k)]).
  assert (Hs:rho<=maxS F) by (unfold F;destruct (isV k);cbn [maxS];lia).
  set (V:=blk q (Lp q-1)). pose proof (blk_len q (Lp q-1)) as L. fold V in L.
  pose proof (cl_offset k [] V eq_refl ltac:(intro J;rewrite J in L;cbn in L;lia)) as CV.
  rewrite L in CV. cbn [hc] in CV.
  assert (Cost:usedF F rho rho+usedEnd F+cl k [] Z=3*S rho+S (cl k [] V)).
  { pose proof (usedF_eq F rho rho HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
    destruct (phiF_end F HF) as [e He]. pose proof (roundT_c _ _ _ _ _ He) as J. fold (usedEnd F) in J.
    pose proof (roundT_cells _ _ _ _ _ He) as T.
    assert (H:cellsF F rho=cl k [] Z) by (destruct k;reflexivity).
    assert (M:rl (enc (fst (endF F)))+tlen (snd (endF F))=S (cl k [] V)) by (destruct k;reflexivity).
    rewrite H in U. unfold cellsF,encF in U. cbn [fst snd] in U. lia. }
  set (g:=Z.to_nat (gfrz q Iv)).
  assert (P:usedF F rho rho+usedEnd F+g=b).
  { unfold g,gfrz,cwx in *. fold V in Hg |- *. lia. }
  exists (S (3*S rho+j)). split;[|lia]. eapply evstep_progress_trans;[exact Run|].
  pose proof (phi_life_end F rho g (ls l K) j r HF Hs) as T. rewrite P in T.
  assert (J:cfgK k [] Z (ls l K) j ([S0]^^b *> r) =
    cfgR (ls l K) j (enc (fst (phiF F rho))) (tc (snd (phiF F rho)) *> [S0]^^b *> r))
    by (destruct k;reflexivity).
  rewrite J. eapply progress_trans;[exact T|].
  unfold freeze_tape,F. destruct (isV k) eqn:E0.
  - apply lin3w_episodes.ovf_pp_wipe.
  - rewrite <- (lin3e58_eb.wov_fzB (q-1) _ ltac:(lia)).
    replace (S (q-1)) with q by lia. apply lin3w_episodes.ovf_pp_wipe.
Qed.
End lin3e136_frz.

Module lin3e136_ev.
Import lin3e126_read lin3f79_train lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3c3_marker lin3e93_sweep lin3e107_cfold lin3e136_gap lin3e203_ret
 lin3d25_train.
(* Blanks behind a register may be counted into its gap: they lower its value. *)
Lemma join_gap k Hd q V W G a : Rep (k,Hd,q,V) W G -> Rep (k,Hd,q,(V-Z.of_nat a)%Z) W (G+N.of_nat a).
Proof. intros (A & B & C & D). split;[exact A|]. split;[exact B|]. split;[exact C|]. lia. Qed.
(* Appending g blanks to a register subtracts g from its reading.
   Its contribution to the left counter is unchanged. *)
Theorem settle k q V W G g : 2<=q -> Rep (k,[0],q,V) W G ->
 (12*Z.of_nat q<=V)%Z -> (exitCost q V<=Z.of_nat g)%Z ->
 forall l n r, exists y,
 (Z.of_nat y=Z.of_nat (n+cl k [0%nat] W+N.to_nat G)+V+p4 (S q)-4*Z.of_nat q+tofs k)%Z /\
 (p4 (S q)+2<=Z.of_nat y)%Z /\
 cfgK k [0] W l n ([S0]^^(N.to_nat G) *> [S0]^^g *> r) -[tm]->+
 lin3t_round.CHr l [2;y] [Tp] ([S0]^^(6*Lp (q-1)) *>
   train (endBy k) (q-1) (remains q V g) r).
Proof.
 intros Q R Low Paid l n r. pose proof (join_gap _ _ _ _ _ _ g R) as U. destruct R as (NE & L & H & A).
 assert (E:gdead q (V-Z.of_nat g)=(Z.of_nat g-exitCost q V)%Z) by (unfold gdead,exitCost;ring).
 destruct (death k 0 q _ _ _ Q U ltac:(lia) ltac:(lia) l n r) as (y & Run & Price).
 exists y. split;[lia|]. split;[destruct k;cbn [tofs] in Price;lia|].
 rewrite E,N2Nat.inj_add,Nat2N.id,zeros_add in Run. exact Run.
Qed.
(* The marker read by a register whose value is known, with no more blanks than it asks for. *)
Lemma exact_mark h q I : (16*Z.of_nat q+24<=I+Z.of_nat h*p4 (S q))%Z -> let a:=16*q+24 in
 lin3f79_base.StepOKL (KE,[h],q,I) (fun r=>mk6 *> [S0]^^a *> r) (6+a) (KE,[h],S q,(4*I+4-Z.of_nat a)%Z).
Proof.
 intros L a. assert (M:Read (KE,[h],q,I) Mark (N.of_nat a) (KE,[h],S q,(4*I+4-Z.of_nat a)%Z)).
 { destruct (bres_spec I) as (_ & _ & B). destruct (bres I) as [|[|[|[|u]]]] eqn:EB;[| | | |lia];
     (eapply read_keep;[rewrite EB;reflexivity|reflexivity|reflexivity|..]);cbn [fee low more plus];rewrite ?p4_0,?p4_1,?p4_2;unfold lval,a;rewrite ?EB;cbn [lin3e82_word.hv];lia. }
 unfold Read in M. rewrite Nat2N.id in M. exact M.
Qed.
End lin3e136_ev.

Module lin3e197_turn.
Import Individual62 lin3c2_phi lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e107_cfold
 lin3e136_gap lin3e15_psi lin3e136_ev lin3c3_marker lin3s7_blk lin3e93_sweep.
Lemma high p : length (WP p) = p /\ enc (phiO p (Lp p)) = regP [1] (WP p) /\
  (Ew (WP p) + Z.of_N (cellsW (WP p)) = p4 (S p) - 2 * Z.of_nat p - 4)%Z.
Proof.
  pose proof (Lp_pos p). destruct (ew_blk p (Lp p - 1) ltac:(lia)) as (_ & V). split; [apply blk_len|]. split; [|rewrite p4_Lp; unfold WP; lia].
  unfold WP. rewrite <- code_reg by lia. do 2 f_equal. unfold sof. cbn [Nat.eqb]. lia.
Qed.
Definition upcost p := usedF (FO p tE) (2*Lp p-2) (Lp p-2).
Definition launch p l G r := cfgR l 2 (enc (phiO p (2*Lp p-2))) ([S0]^^G *> r).
Definition surplus p G :=
  (2*p4 (S p) - 2*Z.of_nat p - 10 - Z.of_N (cellsW (wFresh p)) - Z.of_nat G)%Z.
Lemma lift_cost p : 1<=p ->
  (Z.of_nat (upcost p) = 3*Z.of_nat (Lp p) - 5
    + Z.of_N (cellsW (WP p)) - Z.of_N (cellsW (wFresh p)))%Z.
Proof.
  intro P. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  destruct (fresh_word p P) as (X & _ & _ & L & _).
  destruct (high p) as (M & Y & _).
  pose proof (usedF_eq (FO p tE) (2*Lp p-2) (Lp p-2) (or_introl eq_refl)
    ltac:(cbn [maxS]; lia) ltac:(lia)) as U. fold (upcost p) in U.
  replace (2*Lp p-2-(Lp p-2)) with (Lp p) in U by lia.
  unfold cellsF, encF in U. cbn [phiF fst snd] in U. rewrite X,Y in U.
  rewrite !rl_regP, L,M in U by reflexivity. cbn [hc] in U. lia.
Qed.
Lemma cross p G : 1<=p -> 4*Lp p <= G ->
  Rep (KE,[1],p,(surplus p G - p4 (S p))%Z) (WP p) (N.of_nat (G-upcost p)) /\
  forall l r, launch p l G r -[tm]->+
   cfgK KE [1] (WP p) l (3*(Lp p-2)+2) ([S0]^^(G-upcost p) *> r).
Proof.
  intros P B. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia)
    (Lp p-2) ltac:(lia)) as T. fold (upcost p) in T.
  destruct (high p) as (L & Y & E).
  split.
  - split; [intro J; rewrite J in L; cbn in L; lia|]. split; [exact L|]. split; [reflexivity|].
    unfold Eh. rewrite L, <- p4_eq. cbn [hv]. unfold surplus.
    pose proof (lift_cost p P). rewrite p4_Lp in *. lia.
  - intros l r.
    pose proof (phi_jump_plus (FO p tE) (2*Lp p-2) (Lp p-2) (G-upcost p) l 2 r
      (or_introl eq_refl) ltac:(cbn [maxS]; lia) ltac:(lia)) as R.
    fold (upcost p) in R.
    replace (upcost p+(G-upcost p)) with G in R by lia.
    replace (2*Lp p-2-(Lp p-2)) with (Lp p) in R by lia.
    cbn [phiF fst snd] in R. rewrite Y in R.
    exact R.
Qed.
Definition gap1 p := 6 * Lp (p-1).
Definition afterI p G := (p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4)%Z.
Definition shrink p G := Z.to_nat (Ew (wFresh p) - afterI p G).
Definition permit p G :=
  2<=p /\ 4*Lp p <= G /\
  (16*Z.of_nat p + 24 <= surplus p G /\
   afterI p G <= Ew (wFresh p))%Z.
Theorem one_descent p G : permit p G -> forall l r, exists X,
  launch p l G (mk6 *> [S0]^^(gap1 p) *> r) -[tm]->+
  launch p (ls l [2;X]) (shrink p G) r /\
  (Z.of_nat G <= Z.of_nat X <= Z.of_nat G + Z.of_nat (gap1 p) + 4)%Z.
Proof.
  intros (P & B & L & U) l r.
  destruct (cross p G ltac:(lia) B) as (HR & R).
  set (I:=(surplus p G-p4 (S p))%Z) in *. set (b:=gap1 p-(16*p+24)).
  destruct (fresh_word p ltac:(lia)) as (Code & _ & _ & _ & _ & E). rewrite <- p4_eq in E.
  unfold afterI in U. pose proof (lin3e93_sweep.fourS p) as F4. assert (Gb:gap1 p=16*p+24+b) by (unfold b;lia). clearbody b.
  destruct (lin3f79_base.step_run _ _ _ _ _ _ (exact_mark 1 p I ltac:(unfold I;clear - L;lia)) HR l (3*(Lp p-2)+2) ([S0]^^b *> r)) as (W & g0 & n & M1 & T & C).
  apply (join_gap _ _ _ _ _ _ b) in M1. set (g:=(g0+N.of_nat b)%N) in *. set (F:=(4*I+4-Z.of_nat (gap1 p))%Z).
  replace (4*I+4-Z.of_nat (16*p+24)-Z.of_nat b)%Z with F in M1 by (unfold F;clear - Gb;lia).
  assert (A:(12*Z.of_nat (S p)<=F+Z.of_N g+Z.of_nat 1*p4 (S (S p)))%Z) by (unfold F,g,I;rewrite (fourS (S p));clear - L Gb;lia).
  assert (Price:(-(F+bk (S p))=Ew (wFresh p)-afterI p G)%Z).
  { unfold bk,F,I,afterI. replace (S p-1) with p by (clear;lia). clear;lia. }
  destruct (backoff KE 1 (S p) F W g ltac:(clear - P;lia) M1 A ltac:(unfold afterI in Price;clear - Price U;lia) l n r)
    as (X & Run & _ & Cost).
  assert (Eg:N.to_nat g=N.to_nat g0+b) by (unfold g;clear;lia). rewrite Eg in Run,Cost. rewrite zeros_add in Run.
  rewrite Price in Run,Cost. replace (S p-1) with p in Run,Cost by (clear;lia).
  exists X. split.
  - replace ([S0]^^(gap1 p) *> r) with ([S0]^^(16*p+24) *> [S0]^^b *> r) by (rewrite Gb,<-zeros_add;reflexivity).
    eapply progress_evstep_trans;[apply R|].
    unfold launch. rewrite Code. rewrite Nat2N.id in T. exact (evstep_trans _ _ _ _ T Run).
  - clear - P Cost C B U E L Gb. pose proof (lift_cost p ltac:(clear - P;lia)) as K. destruct (fresh_word p ltac:(lia)) as (_ & _ & _ & J & _). destruct (high p) as (J1 & _).
    pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia)).
    pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];clear;lia) (Lp p-2) ltac:(clear;lia)) as M4. fold (upcost p) in M4.
    unfold afterI in Cost. cbn [clS] in C. rewrite Nat2N.id in C. rewrite !cl_P in C,Cost by (try discriminate; reflexivity). cbn [hc] in C,Cost. lia.
Qed.
End lin3e197_turn.
