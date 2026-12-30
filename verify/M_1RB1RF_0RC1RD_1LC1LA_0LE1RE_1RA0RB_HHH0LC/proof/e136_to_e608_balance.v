(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb
 e108_to_xv8_fall e126_to_e133_vlife e12_to_e12_place e15_to_e17_bval e17_to_e54_endl e50_to_e54_e3end e50_to_e87_run e51_to_e107_sweep e51_to_z07_low
 e54_to_e90_res e61_to_e112_gap e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count s_frame_to_shed.
From L3 Require lin3e126_frz2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e136_gap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3s7_blk lin3e15_psi lin3e17_any lin3e82_word
 lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3c1_entry lin3e51_blife lin3e51_wake lin3e93_sweep lin3e107_cons lin3e107_cfold lin3s3_fdesc
 lin3s3_vdesc lin3s5_vdesc lin3e133_vlife lin3e126_dv.
Lemma p4_Lp q : p4 (S q) = (3 * Z.of_nat (Lp q) + 1)%Z.
Proof. rewrite p4_eq. pose proof (lin3e9_unit.pow4_Lp q) as E. rewrite LpN_eq in E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow in E. lia. Qed.
Definition W0 (p : nat) : list ps := blk p (Lp p - 3).
Lemma W0_facts p : 1 <= p -> okG (W0 p) /\ length (W0 p) = p /\ W0 p <> [] /\
  phiO p (2 * Lp p - 2) = (2 :: [0]) ++ dg (W0 p) ++ [0] /\ phiVO p (2 * Lp p - 2) = (vbody [0] (W0 p), vtail (W0 p)) /\
  (Ew (W0 p) + Z.of_N (cellsW (W0 p)) = p4 (S p) - 2 * Z.of_nat p - 10)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. unfold W0.
  assert (HN : (N.of_nat (Lp p - 3) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 3))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  assert (HL : length (blk p (Lp p - 3)) = p) by apply blk_len.
  split; [exact Hok|]. split; [exact HL|]. split; [intro E; rewrite E in HL; cbn in HL; lia|].
  destruct (fresh_codes p Hp) as [A B]. split;[exact A|]. split;[exact B|].
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3. rewrite Ew_Ev, HL in E3.
  rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. rewrite p4_Lp. lia.
Qed.
(* Removing the head always adds 5*4^q to the represented value.
   The single gap below is what remains after writing the fresh word. *)
Definition bk q := (5*p4 q - Ew (W0 (q-1)))%Z.
Lemma back_cost q : 2<=q ->
  bk q=(p4 (S q)+2*Z.of_nat q+8+Z.of_N (cellsW (W0 (q-1))))%Z.
Proof.
  intro H. destruct (W0_facts (q-1) ltac:(lia)) as (_ & _ & _ & _ & _ & E).
  replace (S (q-1)) with q in E by lia. unfold bk. rewrite !p4_eq, p4S. rewrite p4_eq in E. lia.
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
  forall l n r, exists rho j g, 1<=rho<Lp q /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
      cfgK k Hd (blk q rho) l j ([S0]^^g *> r) /\
    j+cl k Hd (blk q rho)+g=n+cl k Hd W+N.to_nat G /\
    (Z.of_nat (j+3*rho+5+hc Hd)=Z.of_nat (n+cl k Hd W)+Iv+Z.of_N G+
     hv Hd*p4 (S q)-4*Z.of_nat q+tofs k)%Z.
Proof.
  intros (NE & L & H & E) Low Paid l n r. unfold Eh in E. rewrite L,<-p4_eq in E.
  destruct (norm_run (isV k) (kT k) Hd W H (inOK_k k W NE) NE ltac:(rewrite L;lia))
    as (Y & t & c & OK & Pos & LY & EY & C & T & Cost & Run).
  destruct (okG_blk Y OK) as (F & Limit & Code). rewrite LY,L in Limit,Code. rewrite LpN_eq in Limit.
  pose proof (idx3 Y F) as Index. rewrite Ew_Ev in Index.
  pose proof (cl_offset k Hd W H NE).
  pose proof (cl_offset k Hd Y H ltac:(intro Z;subst Y;destruct W;[contradiction|discriminate])).
  exists (N.to_nat (idx Y)),(3*t+n),(N.to_nat G-c). split;[lia|].
  rewrite <-blkN_eq,N2Nat.id,Code. split;[|split;lia].
  replace (N.to_nat G) with (c+(N.to_nat G-c)) at 1 by lia.
  rewrite zeros_add. exact (Run l n _).
Qed.

Definition carrier k := ladder (isV k) (kT k).
Definition freshR k p := encF (carrier k p) (2*Lp p-2).

Lemma fresh_code k p : 1<=p ->
  freshR k p=(rin (isV k) [0] (W0 p),tin (isV k) (kT k) (W0 p)).
Proof.
  intro H. destruct (W0_facts p H) as (_ & _ & _ & A & B & _).
  unfold freshR,carrier,ladder,encF. destruct (isV k);cbn [phiF];rewrite ?A,?B;reflexivity.
Qed.

(* The length balance specifies the outgoing gap for both encodings. *)
Lemma drop_word k h p rho l n G g r :
  1<=p -> h<=1 -> 1<=rho<Lp (S p) ->
  let Z:=blk (S p) rho in let s:=sof (S p) h rho in
  G+cl k [h] Z=3*s+12+cl k [0] (W0 p)+g ->
  cfgK k [h] Z l n ([S0]^^G *> r) -[tm]->*
  cfgK k [0] (W0 p) (ls l [2;6+3*s+n]) 2 ([S0]^^g *> r).
Proof.
  intros Hp Hh [Lo Hi] Z s E. set (F:=carrier k (S p)).
  assert (A:encF F s=(rin (isV k) [h] Z,tin (isV k) (kT k) Z)).
  { destruct (codes_sof (S p) h rho Hh Lo Hi) as [O V].
    unfold F,carrier,ladder,encF,s. destruct (isV k);cbn [phiF];rewrite ?O,?V;reflexivity. }
  pose proof (fresh_code k p Hp) as B. unfold freshR in B.
  pose proof (drop_level (isV k) (kT k) p s n G g l r (kT_ok k) Hp
    (sof_le _ _ _ Hi)) as D.
  cbv zeta in D. unfold on_level,cellsF,entry in D. fold (carrier k p) (carrier k (S p)) F in D.
  rewrite A,B in D. apply D. exact E.
Qed.
Theorem backoff k h q Iv W G : 2 <= q -> Rep (k, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z ->
  (Iv + bk q <= 0)%Z ->
  let G' := Z.to_nat (- (Iv + bk q)) in
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl k [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + tofs k)%Z /\
    (X + 4) + 2 + cl k [0] (W0 (q - 1)) + G' = n + cl k [h] W + N.to_nat G.
Proof.
  intros Hq HR HL HB G' l n r.
  pose proof HR as (_ & _ & Hh & _). cbn [hok] in Hh. apply Nat.leb_le in Hh.
  unfold G'. rewrite (back_cost q Hq) in HB |- *.
  assert (Paid:(Iv+hv [h]*p4 (S q)<=0)%Z).
  { pose proof (p4_Lp q). cbn [hv]. destruct h as [|[|h]];lia. }
  destruct (canon_gap k [h] q Iv W G HR HL Paid l n r) as (rho & j & g & Lim & R & C & Price).
  set (p:=q-1) in *. assert (Hp:1<=p) by (unfold p;lia). assert (Eq:S p=q) by (unfold p;lia).
  destruct (W0_facts p Hp) as (_ & L & N & _).
  pose proof (cl_offset k [0] (W0 p) eq_refl N) as Fresh. rewrite L in Fresh.
  cbn [hc hv] in Price,Fresh. pose proof (head_price q h rho Hh).
  exists (6+3*sof q h rho+j). split;[|split;lia].
  eapply evstep_trans;[exact R|]. rewrite <- Eq in Lim |- *.
  apply drop_word;[exact Hp|exact Hh|exact Lim|]. rewrite Eq. lia.
Qed.
Definition gdead (q : nat) (Iv : Z) : Z := (- Iv - p4 (S q) - 8 * Z.of_nat (Lp (q - 1)) - 8)%Z.
Lemma cw0_le p : 1 <= p -> (Z.of_N (cellsW (W0 p)) <= 3 * Z.of_nat p)%Z.
Proof. intro Hp. destruct (W0_facts p Hp) as (_ & HL & _). pose proof (lin3e88_pure.cellsW_le (W0 p)) as H. rewrite HL in H. lia. Qed.
Lemma UKg_W0 p : 1 <= p -> (lin3e108_end.UKg p = 8 * Z.of_nat (Lp p) - 2 * Z.of_nat p - 2 - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro Hp. rewrite (lin3e108_end.UKg_gen p Hp). unfold lin3e9_inv.kap, W0. rewrite LpN_eq.
  replace (N.of_nat (Lp p) - 3)%N with (N.of_nat (Lp p - 3)) by lia. rewrite blkN_eq. lia.
Qed.

Lemma closing_gap p : 1<=p ->
  DV p=Bgap p /\ Z.of_nat (Bgap p)=lin3e108_end.UKg p.
Proof.
  intro H. split;[destruct p;[lia|reflexivity]|].
  destruct (W0_facts p H) as (_ & L & _ & A & _).
  pose proof (Bgap_eq p) as E. unfold clO in E. rewrite A in E.
  change (Bgap p + rl (regP [0] (W0 p)) = 8*Lp p+4*p+9) in E.
  rewrite rl_regP, L in E by reflexivity.
  rewrite (UKg_W0 p H). cbn [hc] in E. lia.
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
  pose proof (back_cost q Q) as E. pose proof (proj2 (closing_gap (q-1) ltac:(lia))) as B.
  rewrite UKg_W0 in B by lia.
  assert (F:(-(Iv+bk q)=Z.of_nat (Bgap (q-1))+gdead q Iv)%Z)
    by (unfold gdead;lia).
  destruct (backoff k h q Iv W G Q R L ltac:(lia) l n r) as (X & Run & P & _).
  exists X. split;[|exact P]. rewrite F in Run. rewrite Z2Nat.inj_add, Nat2Z.id in Run by lia.
  rewrite fresh_code by lia. exact Run.
Qed.
Import lin3c3_marker lin3d25_comp lin3d26_walk lin3d27_death lin3d40_hp lin3m1_shed lin3d44_partial lin3e12_place.

(* After closing, every carrier has the same two counters and prefix.
   Only the train behind the prefix depends on the carrier. *)
Definition last_train k P r :=
  match k with
  | KE => trainR (dts P) (Db *> r)
  | K1 => trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> r)
  | KV => trainR (dts P) (Dv *> r)
  end.

Lemma close_one P g lb r : 1<=P ->
  cfgR lb 2 (fst (freshR K1 P)) (tc (snd (freshR K1 P)) *> [S0]^^(Bgap P+g) *> r) -[tm]->*
  lb {{C}}> [S1;S0] *> [S0]^^(S (6*Lp P)) *> last_train K1 P ([S0]^^g *> r).
Proof.
  intro HP.
  pose proof (proj2 (closing_gap P HP)) as EU. unfold lin3e108_end.UKg in EU.
  set (G' := lin3e51_blife.Bgap P + g).
  pose proof (train_free_x P (Z.of_nat G' - Uout P) G' lb [] [] 2 r HP (Forall_nil _) ltac:(lia) ltac:(unfold G'; lia)) as T.
  change (fresh P) with (2 * Lp P - 2) in T. cbn [app] in T.
  change (ls lb []) with lb in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd P HP) in T.
  change (fw [] (repeat Tp (S (6 * Lp P - 1)))) with (repeat Tp (S (6 * Lp P - 1))) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite !rs_rep in T. fold (dtr P) in T.
  pose proof (Lp_pos P) as HLp.
  replace (S (6 * Lp P - 1)) with (6 * Lp P) in T by lia.
  replace (Z.to_nat (Z.of_nat G' - Uout P - Kd P)) with (g) in T by (unfold G'; lia).
  rewrite zeros_r in T. exact (progress_evstep _ _ _ T).
Qed.

Theorem death k h q Iv W G : 2<=q -> Rep (k,[h],q,Iv) W G ->
  (12*Z.of_nat q<=Iv+Z.of_N G+Z.of_nat h*p4 (S q))%Z -> (0<=gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    ls l [2;X] {{C}}> [S1;S0] *> [S0]^^(S (6*Lp (q-1))) *>
      last_train k (q-1) ([S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X=Z.of_nat (n+cl k [h] W)+Iv+Z.of_N G+p4 (S q)-4*Z.of_nat q+tofs k)%Z.
Proof.
  intros Q R L D l n r.
  destruct (at_closing k h q Iv W G Q R L D l n r) as (X & Run & E).
  exists X. split;[|exact E].
  (* The incoming base ends with two zeros. The outgoing counter ends with one. *)
  apply evstep_progress;[|unfold cfgK,cfgR,CHr,base;discriminate].
  eapply evstep_trans;[exact Run|].
  set (p:=q-1) in *. assert (H:1<=p) by (unfold p;lia).
  set (g:=Z.to_nat (gdead q Iv)). destruct k.
  - eapply evstep_trans;[exact (Bdesc p H (ls l [2;X]) _ g r (Bgap_eq p))|].
    exact (result_run _ _ _ _ (ls l [2;X]) (result_B p ([S0]^^g *> r))).
  - apply close_one. exact H.
  - rewrite <- (proj1 (closing_gap p H)).
    eapply evstep_trans;[exact (Vdesc p H (ls l [2;X]) g r)|].
    exact (result_run _ _ _ _ (ls l [2;X]) (result_V p ([S0]^^g *> r) H)).
Qed.
End lin3e136_gap.

Module lin3e203_ret.
Import lin3k_phi lin3d25_train lin3e51_wake lin3e136_gap lin3e126_dv lin3e93_sweep.
Definition power q := (4^Z.of_nat (q+3))%Z.
Definition exitCost q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition remains q V g := Z.to_nat (Z.of_nat g-exitCost q V).
Lemma price_bound q V : 2<=q -> (0<=V<=p4 (S q))%Z ->
 (V<=exitCost q V<=16*p4 q /\ power q=64*p4 q)%Z.
Proof.
 intros Q V0. pose proof (p4_Lp (q-1)) as L. replace (S (q-1)) with q in L by lia.
 unfold exitCost,power. rewrite <-p4_eq. replace (q+3) with (S (S (S q))) by lia.
 rewrite !p4_eq in V0,L. rewrite !p4_eq,!lin3e17_any.p4S. rewrite lin3e17_any.p4S in V0. lia.
Qed.
Definition end_train q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Dv *> [S0]^^h *> r).
End lin3e203_ret.

Module lin3e136_dv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e82_word lin3c1_entry lin3e51_wake lin3e93_sweep lin3e107_cfold
 lin3s3_vdesc lin3s5_vdesc lin3e133_vlife lin3e126_dv lin3e136_gap.
Lemma cl_V Hd W : hok Hd = true -> W <> [] -> cl KV Hd W = 6 * length W + N.to_nat (cellsW W) + 4 + hc Hd.
Proof. intros HH Hne. unfold cl. cbn [isV kT rin tin]. exact (rl_regV Hd W HH Hne). Qed.
End lin3e136_dv.

Module lin3e136_frz.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e82_word lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even
 lin3e136_gap lin3e136_dv.
Definition cwx (q : nat) : Z := Z.of_N (cellsW (blk q (Lp q - 1))).
Definition gfrz (q : nat) (Iv : Z) : Z := (- Iv - 2 * Z.of_nat q - 4 - cwx q)%Z.
Definition freeze_tape k q r :=
  if isV k then fzV q r else fzB (q-1) (tc (kT k) *> r).
Definition freeze_count k (x:Z) :=
  if isV k then x else (x-4-Z.of_nat (tlen (kT k)))%Z.
(* Overflow changes the first digit of the last word from two to three,
   adding exactly one cell. The rest of the register is left untouched. *)
Theorem freeze k q Iv W G : (if isV k then 1 else 2)<=q -> Rep (k,[],q,Iv) W G ->
  (12*Z.of_nat q<=Iv+Z.of_N G)%Z -> (0<=gfrz q Iv)%Z ->
  forall l K n r, exists X,
    cfgK k [] W (ls l K) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp X) (freeze_tape k q ([S0]^^(Z.to_nat (gfrz q Iv)) *> r)) /\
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
  destruct (phi_life_end F rho g (ls l K) j r HF Hs) as (t & _ & T). rewrite P in T.
  assert (J:cfgK k [] Z (ls l K) j ([S0]^^b *> r) =
    cfgR (ls l K) j (enc (fst (phiF F rho))) (tc (snd (phiF F rho)) *> [S0]^^b *> r))
    by (destruct k;reflexivity).
  rewrite J. eapply evstep_progress_trans;[exact (without_counter _ _ _ _ T)|].
  unfold freeze_tape,F. destruct (isV k) eqn:E0.
  - apply lin3w_episodes.ovf_pp_wipe.
  - rewrite <- (lin3e58_eb.wov_fzB (q-1) _ ltac:(lia)).
    replace (S (q-1)) with q by lia. apply lin3w_episodes.ovf_pp_wipe.
Qed.
End lin3e136_frz.

Module lin3e136_ev.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e93_sweep
 lin3e107_cfold lin3e52_even lin3e126_dv lin3e136_gap lin3e136_dv lin3e136_frz lin3e203_ret.
Lemma after_step s obj len k Hd q F0 (g2 : nat) : StepOKC s obj len (k, Hd, q, F0) ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n',
    Rep (k, Hd, q, (F0 - Z.of_nat g2)%Z) W' G' /\ g2 <= N.to_nat G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k Hd W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + cl k Hd W' + N.to_nat G' = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros HS W G HR l n r. destruct (HS W G HR l n ([S0]^^g2 *> r)) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  exists W1, (G1 + N.of_nat g2)%N, n1. cbn [cfgS clS] in *.
  destruct HR1 as (A & B & C & D).
  split; [split; [exact A|]; split; [exact B|]; split; [exact C|]; lia|].
  split; [lia|]. split; [|lia].
  replace (N.to_nat (G1 + N.of_nat g2)) with (N.to_nat G1 + g2) by lia. rewrite zeros_add. exact R1.
Qed.
(* Appending g blanks to a register subtracts g from its reading.
   Its contribution to the left counter is unchanged. *)
Theorem settle k q V W G g : 2<=q -> Rep (k,[0],q,V) W G ->
 (12*Z.of_nat q<=V)%Z -> (exitCost q V<=Z.of_nat g)%Z ->
 forall l n r, exists y,
 (Z.of_nat y=Z.of_nat (n+cl k [0%nat] W+N.to_nat G)+V+p4 (S q)-4*Z.of_nat q+tofs k)%Z /\
 (p4 (S q)+2<=Z.of_nat y)%Z /\
 cfgK k [0] W l n ([S0]^^(N.to_nat G) *> [S0]^^g *> r) -[tm]->+
 lin3w_wipe.CHr l [2;y] [Tp] ([S0]^^(6*Lp (q-1)) *>
   last_train k (q-1) ([S0]^^(remains q V g) *> r)).
Proof.
 intros Q (NE & L & H & A) Low Paid l n r.
 assert (U:Rep (k,[0],q,(V-Z.of_nat g)%Z) W (G+N.of_nat g)).
 { split;[exact NE|]. split;[exact L|]. split;[exact H|]. lia. }
 assert (E:gdead q (V-Z.of_nat g)=(Z.of_nat g-exitCost q V)%Z) by (unfold gdead,exitCost;ring).
 destruct (death k 0 q _ _ _ Q U ltac:(lia) ltac:(lia) l n r) as (y & Run & Price).
 exists y. split;[lia|]. split;[destruct k;cbn [tofs] in Price;lia|].
 rewrite E,N2Nat.inj_add,Nat2N.id,zeros_add in Run. exact Run.
Qed.
(* A register read spends b of the g blanks. The charged counter and
   signed value change by opposite amounts, so b drops out of both
   the returned counter and the price of the final train. *)
Theorem close_after s word len k q V b g W G :
 2<=q -> (12*Z.of_nat q<=V-Z.of_nat b)%Z ->
 (exitCost q V<=Z.of_nat g)%Z ->
 StepOKC s (fun r=>word ([S0]^^b *> r)) (len+b) (k,[0],q,(V-Z.of_nat b)%Z) ->
 Rep s W G ->
 forall l n r, exists y,
 (Z.of_nat y=Z.of_nat (n+clS s W+N.to_nat G+len)+V+p4 (S q)-4*Z.of_nat q+tofs k)%Z /\
 (p4 (S q)+2<=Z.of_nat y)%Z /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> word ([S0]^^g *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] ([S0]^^(6*Lp (q-1)) *>
   last_train k (q-1) ([S0]^^(remains q V g) *> r)).
Proof.
 intros Q Low Paid Step H l n r.
 assert (B:b<=g) by (pose proof (p4_Lp q);unfold exitCost in Paid;lia).
 destruct (Step W G H l n ([S0]^^(g-b) *> r)) as (X & U & j & Xrep & Run & Cost).
 destruct (settle k q _ _ _ (g-b) Q Xrep Low ltac:(unfold exitCost in *;lia) l j r)
   as (y & Price & Bound & Down).
 cbn [clS] in Cost. exists y. split;[lia|]. split;[exact Bound|].
 replace (remains q (V-Z.of_nat b) (g-b)) with (remains q V g) in Down by
   (unfold remains,exitCost;f_equal;lia).
 replace g with (b+(g-b)) at 1 by lia. rewrite zeros_add.
 exact (evstep_trans _ _ _ _ Run (progress_evstep _ _ _ Down)).
Qed.
(* Leave the excess blanks outside the marker until after reading it.
   The same step applies at the first descent and at the final return. *)
Lemma plain_marker h q I W G g : Rep (KE,[h],q,I) W G ->
 (16*Z.of_nat q+24<=I+Z.of_nat h*p4 (S q))%Z -> 16*q+24<=g ->
 let F:=(4*I+4-Z.of_nat g)%Z in
 forall l n r, exists Y B j, Rep (KE,[h],S q,F) Y B /\
   (12*Z.of_nat (S q)<=F+Z.of_N B+Z.of_nat h*p4 (S (S q)))%Z /\
   cfgK KE [h] W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^g *> r) -[tm]->*
    cfgK KE [h] Y l j ([S0]^^(N.to_nat B) *> r) /\
   j+cl KE [h] Y+N.to_nat B=n+cl KE [h] W+N.to_nat G+6+g.
Proof.
 intros H L A F l n r. set (a:=16*q+24) in *. set (b:=g-a).
 assert (M:vmk (KE,[h],q,I) (N.of_nat a)=Some (KE,[h],S q,(4*I+4-Z.of_nat a)%Z)).
 { unfold vmk,lval,a. rewrite nat_N_Z. cbn [lin3e82_word.hv].
   destruct (bres I) as [|[|[|[|u]]]];
     repeat match goal with |- context[(?x<=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end; reflexivity. }
 pose proof (StepOKC_mk _ _ _ M) as Step. rewrite Nat2N.id in Step.
 destruct (after_step _ _ _ _ _ _ _ b Step W G H l n r) as (Y & B & j & R & Size & Run & C).
 replace (4*I+4-Z.of_nat a-Z.of_nat b)%Z with F in R by (unfold F,b;lia).
 exists Y,B,j. split;[exact R|]. split.
 - unfold F,b,a in *. rewrite !p4_eq in L |- *. rewrite (lin3e17_any.p4S (S q)).
   replace (Z.of_nat h*(4*4^Z.of_nat (S q)))%Z with (4*(Z.of_nat h*4^Z.of_nat (S q)))%Z by ring. lia.
 - split;[|cbn [clS] in C;unfold b in *;lia].
   replace g with (a+b) by (unfold b;lia). rewrite zeros_add. exact Run.
Qed.
End lin3e136_ev.

Module lin3e197_turn.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e107_cfold lin3e136_gap
 lin3e15_psi lin3e136_ev lin3c3_marker lin3t_lang lin3s7_blk lin3e93_sweep.
Definition W1 p := blk p (Lp p - 1).
Lemma high p : 1 <= p -> length (W1 p) = p /\
  phiO p (Lp p) = (2 :: [1]) ++ dg (W1 p) ++ [0] /\
  (Ew (W1 p) + Z.of_N (cellsW (W1 p)) = p4 (S p) - 2 * Z.of_nat p - 4)%Z.
Proof.
  intro Hp. pose proof (Lp_pos p). unfold W1.
  assert (HN : (N.of_nat (Lp p - 1) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 1))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  split; [apply blk_len|]. split.
  - unfold phiO. rewrite Nat.leb_refl. destruct (Lp p =? 0) eqn:D; [apply Nat.eqb_eq in D; lia|reflexivity].
  - destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E.
    rewrite Ew_Ev, blk_len in E. rewrite <- blkN_eq in E at 1. rewrite idx_blkN in E by exact HN.
    rewrite p4_Lp. lia.
Qed.
Definition upcost p := usedF (FO p tE) (2*Lp p-2) (Lp p-2).
Definition launch p l G r := cfgR l 2 (enc (phiO p (2*Lp p-2))) ([S0]^^G *> r).
Definition surplus p G :=
  (2*p4 (S p) - 2*Z.of_nat p - 10 - Z.of_N (cellsW (W0 p)) - Z.of_nat G)%Z.
Lemma lift_cost p : 1<=p ->
  (Z.of_nat (upcost p) = 3*Z.of_nat (Lp p) - 5
    + Z.of_N (cellsW (W1 p)) - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro P. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  destruct (W0_facts p P) as (_ & L & _ & X & _).
  destruct (high p P) as (M & Y & _).
  pose proof (usedF_eq (FO p tE) (2*Lp p-2) (Lp p-2) (or_introl eq_refl)
    ltac:(cbn [maxS]; lia) ltac:(lia)) as U. fold (upcost p) in U.
  replace (2*Lp p-2-(Lp p-2)) with (Lp p) in U by lia.
  unfold cellsF, encF in U. cbn [phiF fst snd] in U. rewrite X,Y in U.
  change (enc ((2 :: [0]) ++ dg (W0 p) ++ [0])) with (regP [0] (W0 p)) in U.
  change (enc ((2 :: [1]) ++ dg (W1 p) ++ [0])) with (regP [1] (W1 p)) in U.
  rewrite !rl_regP, L,M in U by reflexivity. cbn [hc] in U. lia.
Qed.
Lemma cross p G : 1<=p -> 4*Lp p <= G ->
  Rep (KE,[1],p,(surplus p G - p4 (S p))%Z) (W1 p) (N.of_nat (G-upcost p)) /\
  forall l r, launch p l G r -[tm]->+
   cfgK KE [1] (W1 p) l (3*(Lp p-2)+2) ([S0]^^(G-upcost p) *> r).
Proof.
  intros P B. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia)
    (Lp p-2) ltac:(lia)) as T. fold (upcost p) in T.
  destruct (high p P) as (L & Y & E).
  split.
  - split; [intro J; rewrite J in L; cbn in L; lia|]. split; [exact L|]. split; [reflexivity|].
    unfold Eh. rewrite L, <- p4_eq. cbn [hv]. unfold surplus.
    pose proof (lift_cost p P). rewrite p4_Lp in *. lia.
  - intros l r.
    destruct (phi_jump (FO p tE) (2*Lp p-2) (Lp p-2) (G-upcost p) l 2 r
      (or_introl eq_refl) ltac:(cbn [maxS]; lia) ltac:(lia)) as (t & H & R).
    fold (upcost p) in R.
    replace (upcost p+(G-upcost p)) with G in R by lia.
    replace (2*Lp p-2-(Lp p-2)) with (Lp p) in R by lia.
    cbn [phiF fst snd] in R. rewrite Y in R.
    destruct t; [lia|eapply multistep_progress; exact R].
Qed.
Definition gap1 p := 6 * Lp (p-1).
Definition afterI p G := (p4 (S p) - Z.of_nat (gap1 p) + 4*surplus p G + 4)%Z.
Definition shrink p G := Z.to_nat (Ew (W0 p) - afterI p G).
Lemma base_scale p : p4 (S (S p)) = (4 * p4 (S p))%Z.
Proof. rewrite !p4_eq, p4S. reflexivity. Qed.
Definition permit p G :=
  2<=p /\ 4*Lp p <= G /\
  (16*Z.of_nat p + 24 <= surplus p G /\
   afterI p G <= Ew (W0 p))%Z.
Theorem one_descent p G : permit p G -> forall l r, exists X,
  launch p l G (mk6 *> [S0]^^(gap1 p) *> r) -[tm]->+
  launch p (ls l [2;X]) (shrink p G) r /\
  X + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Proof.
  intros (P & B & L & U) l r.
  destruct (cross p G ltac:(lia) B) as (HR & R).
  set (I:=(surplus p G-p4 (S p))%Z).
  set (F:=(4*I+4-Z.of_nat (gap1 p))%Z).
  destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & Code & _ & E).
  unfold afterI in U. pose proof (base_scale p).
  destruct (plain_marker 1 p I _ _ (gap1 p) HR ltac:(unfold I;lia) ltac:(lia)
    l (3*(Lp p-2)+2) r) as (W & g & n & M & A & T & C).
  assert (Price:(-(F+bk (S p))=Ew (W0 p)-afterI p G)%Z).
  { unfold bk,F,I,afterI. replace (S p-1) with p by lia. lia. }
  destruct (backoff KE 1 (S p) F W g ltac:(lia) M A ltac:(unfold afterI in Price;lia) l n r)
    as (X & Run & _ & Cost).
  rewrite Price in Run,Cost. replace (S p-1) with p in Run,Cost by lia.
  exists X. split;[|unfold shrink;lia]. eapply progress_evstep_trans;[apply R|].
  unfold launch. rewrite Code. rewrite Nat2N.id in T. exact (evstep_trans _ _ _ _ T Run).
Qed.
End lin3e197_turn.

Module lin3e608_balance.
Import lin3s7_blk Individual62 lin3e105_tw lin3e107_cfold lin3e136_dv lin3e82_word lin3e15_psi lin3e17_any lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cancel_head h W P :
 okG W -> length W=P -> (h<=1)%nat -> (2<=P)%nat ->
 4+3*Z.of_N (sOf h P W)-Z.of_nat (cl KV [h] W)-Eh [h] W =
 p4 (S P)-4*Z.of_nat P-1.
Proof.
 intros A L H B. destruct (okG_blk W A) as (F & _).
 pose proof (idx3 W F) as X. rewrite Ew_Ev,L in X.
 pose proof (LpN3 P). rewrite cl_V by
  (try (cbn [hok];apply Nat.leb_le;lia);intro J;rewrite J in L;cbn in L;lia).
 change (hc [h]) with (3+h)%nat.
 unfold Eh,sOf,hv. rewrite p4_eq,L.
 destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb];lia.
Qed.
End lin3e608_balance.
