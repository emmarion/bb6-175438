(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c1_to_z09_fold e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e109_to_e112_eb e111_to_e612_bound e12_to_e17_bval
 e17_to_e19_step e22_aend_to_aend e22_to_e122_dig e26_to_e485_digits e33_to_e115_p10 e51_to_e111_item e51_to_e93_frz e55_to_e63_step e56_to_e57_ev
 e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e87_to_e608_exact
 e89_to_e701_range e92_to_e509_factor e93_to_e612_life e98_to_e130_ind.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e123_ea.
Import Znumtheory Zpow_facts lin3e17_law lin3e98_inst lin3e106_link lin3c1_entry lin3e17_word lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind
 lin3e36_res lin3e51_wakef lin3e17_any lin3e84_seq lin3e72_join lin3e96_ind lin3e109_alt lin3e109_cst lin3e93_sweep lin3e15_psi lin3b1_jump lin3s7_blk
 lin3e112_cls lin3e112_join lin3e105_skel lin3e111_marg lin3e123_tg.
Local Open Scope Z_scope.
Lemma lp_seq_ge m : (14 <= lp (seqL m))%nat.
Proof. induction m as [|m IH]; [vm_compute; repeat constructor|]. rewrite lp_S. lia. Qed.
Lemma ea_start m Fb0 : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  fitsT (K1, [], S q, 4 * I + 28 - h) ((K1, 0%nat, S q, bres (4 * I + 28 - h)), 1000000000).
Proof.
  intros Em m0 l ka p P0 nn V q b g h I.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  destruct (odd_premises m0 l ltac:(unfold m0; lia) Ho (memo_seq_closed m) Fb0) as (_ & _ & _ & _ & _ & _ & _ & A1 & A2 & A3 & A4 & _).
  cbv zeta in A1, A2, A3, A4. fold ka p P0 nn V q b g h I in A1, A2, A3, A4.
  assert (ED : p4 (S q) = 4 * 4 ^ Z.of_nat q) by (rewrite p4S', p4_eq; reflexivity).
  set (D := 4 * 4 ^ Z.of_nat q) in *.
  split.
  - unfold fits. repeat split. left. split; [apply bres_lt|reflexivity].
  - exists (4 * I + 28 - h - 2 * D). split.
    + unfold Mg. right. rewrite ED. lia.
    + unfold zl, UU. rewrite ED. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma eb_start m Fb1 : Nat.even m = false ->
  fitsA (scE m Fb1) ((K1, 1%nat, (qE m - 1)%nat, bres (Ew (WcE m) - Z.of_nat (GE m Fb1))), 3 * 2 ^ 30, 2 ^ 20).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em))
    as (_ & _ & _ & _ & _ & _ & N1 & N2 & A1 & A2 & A3 & A4 & A5).
  destruct (eb_seq m Fb1 Em) as (Q1 & _). cbv zeta in N1, N2, A1, A2, A3, A4, A5, Q1.
  pose proof (lp_seq_ge m) as HL.
  set (q := qE m) in *. set (P := (q - 1)%nat).
  assert (Hq : (64 <= q)%nat) by (unfold q; lia).
  set (rho := (LpN P - 4)%N).
  assert (H5 : (5 <= LpN P)%N) by (rewrite LpN_eq; pose proof (lin3c1_entry.Lp_ge5 P ltac:(unfold P; lia)); lia).
  assert (Hr : (rho < LpN P)%N) by (unfold rho; lia).
  pose proof (lin3e15_psi.idx3 (blkN P rho) (lin3e17_word.okG_fex _ (lin3e15_psi.blk_okG P rho Hr))) as E3.
  rewrite (lin3e15_psi.idx_blkN P rho Hr), blkN_length, lin3e17_any.Ew_Ev in E3.
  pose proof (lin3e22_aend.cellsW_le3 (blkN P rho)) as C3. rewrite blkN_length in C3.
  pose proof (lin3e17_law.LpN_Z P) as EL. replace (S P) with q in EL by (unfold P; lia).
  assert (Hhc : (lin3e58_hand.hcost q <= 4)%nat) by (unfold lin3e58_hand.hcost; destruct (snd _); lia).
  assert (EZ : 4 * p4 P = 4 ^ Z.of_nat q) by (rewrite <- p4S', p4_eq; f_equal; unfold P; lia).
  pose proof (BQ_UU q Hq) as BU. pose proof (BQ_ge q) as BG. rewrite p4_eq in BU. unfold UU in BU. change (2 ^ 32) with 4294967296 in BU.
  set (Zq := 4 ^ Z.of_nat q) in *.
  set (hh := hE m) in *. set (II := IE m Fb1) in *.
  unfold fitsA. cbv beta iota. split.
  - unfold fits. repeat split. left. split; [apply bres_lt|reflexivity].
  - split; [discriminate|].
    exists 0%nat, (Ew (blkN P rho) - Z.of_nat (GE m Fb1)), (4 * p4 P - (Ew (blkN P rho) - Z.of_nat (GE m Fb1))).
    split; [reflexivity|]. split; [lia|].
    fold q hh II. rewrite EZ. unfold UU. change (2 ^ 32) with 4294967296. change (2 ^ 30) with 1073741824. change (2 ^ 20) with 1048576.
    set (cw := Z.of_N (cellsW (blkN P rho))) in *.
    assert (EP : Z.of_nat P = Z.of_nat q - 1) by (unfold P; lia).
    assert (Er : Z.of_N rho = Z.of_N (LpN P) - 4) by (unfold rho; lia).
    lia.
Qed.
End lin3e123_ea.

Module lin3e406_items.
Import lin3e107_cfold lin3e130_cy lin3e105_skel lin3e123_tg lin3e123_chk lin3e405_last lin3e406_span lin3e342_fold lin3e123_data.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition can_count x :=
 match x with
 | JOc (OBb p _ _ _) => ((11<=?p) && (p<=?2009427))%N
 | _=>true
 end.
Definition item_part x :=
 match x with
 | JMc r _ _ =>6+Z.of_nat r
 | JOc (OAb ss r _ _) =>seg_part ss+15+Z.of_nat r
 | JOc (OBb p r _ _) =>frozen_part p+Z.of_nat r
 | JOc (OTb ss r _ _) =>seg_part ss+14+Z.of_nat r
 end.
Lemma item_mod x i : can_count x=true -> inItB i (toIt x) ->
 Z.of_nat (ilen1 i) mod 4=item_part x mod 4.
Proof.
 destruct x as [[ss r a b|q r a b|ss r a b]|r a b],i as [[gs g|j g|gs g]|g];
   intros T I0;try contradiction;cbn [item_part ilen1 olen1];
   try (destruct I0 as [X [E _]];unfold rN in E).
 - pose proof (seg_mod _ _ X). lia.
 - subst j. apply andb_prop in T as [A B]. apply N.leb_le in A,B.
   rewrite frozen_mod by lia. lia.
 - pose proof (seg_mod _ _ X). lia.
 - unfold rN in X. lia.
Qed.
Fixpoint item_sum xs :=
 match xs with [] => 0 | x::t => item_part x+item_sum t end.
Lemma items_mod xs its : forallb can_count xs=true -> Forall2 inItB its (map toIt xs) ->
 Z.of_nat (ilen its) mod 4=item_sum xs mod 4.
Proof.
 revert its. induction xs as [|x xs IH];intros its T A;inversion A;subst.
 - reflexivity.
 - apply andb_prop in T as [U V]. cbn [ilen item_sum].
   match goal with
   | M:inItB _ _, F:Forall2 _ _ _ |- _ =>
     pose proof (item_mod _ _ U M);pose proof (IH _ V F)
   end. lia.
Qed.
Definition mark xs ss := (item_sum xs+seg_part ss+15) mod 4.
Lemma span_mod xs ss its gs :
 forallb can_count xs=true -> Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) ->
 span_to_Dd its gs mod 4=mark xs ss.
Proof.
 intros T A B. pose proof (items_mod _ _ T A). pose proof (seg_mod _ _ B).
 unfold mark,span_to_Dd. lia.
Qed.
Lemma count5_ok : forallb can_count (aligned 0)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma end_mark : mark (aligned 0) r5_ss=3.
Proof. vm_compute. reflexivity. Qed.
End lin3e406_items.

Module lin3e395_pad.
Import lin3e51_sweepv lin3e107_sweep lin3e111_item lin3e105_skel lin3e111_marg lin3e123_tg lin3e123_chk lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma pad_bound t o k hl P c :
 TendF t o k hl P c -> (BQ (qK (fst t))<=2*p4 P)%Z.
Proof.
 intros F. specialize (F 0 ltac:(lia)). destruct t as [[[[k0 h] q] x] b].
 destruct F as [L [_ [E _]]]. change (64<=q) in L.
 rewrite kend_shift in E by lia.
 destruct (kend (k0,h,1,x) o 0) as [[[[j u] s] v]|] eqn:A; [|discriminate].
 pose proof (kend_q1 _ _ _ _ _ _ _ _ _ A). injection E as _ _ Eq _.
 change (BQ q<=2*p4 P)%Z.
 pose proof (BQ_UU q L). change UU with 4294967296%Z in H0.
 pose proof (compare_p4 q P ltac:(lia)). pose proof (BQ_nn q). lia.
Qed.
Theorem small_frontier t xs t1 ss t2 k' hl' q' c' : TG t xs t1 -> Tsegs t1 ss t2 -> TendF t2 true k' hl' q' c' ->
  forall its gs s, Forall2 inItB its xs -> segsOK gs ss -> fitsT s t ->
  exists g' s' rho, (Z.of_N g'<=2*p4 q')%Z /\ vsweepY s (its ++ [XO (OA gs g')]) = Some s' /\ fitsT s' ((k', hl', q', rho), c') /\
    forall g, itemsV (its ++ [XO (OA gs g)]) 0inf = itemsV (its ++ [XO (OA gs g')]) 0inf.
Proof.
  intros H1 H2 H3 its gs s HI HG HS.
  destruct (TG_fold t xs t1 H1 its s HI HS) as (s1 & E1 & HS1).
  destruct (Tsegs_ok t1 ss t2 H2 gs s1 HG HS1) as (s2 & E2 & HS2).
  set (g' := Z.to_N (BQ (qK (fst t2)))). pose proof (BQ_nn (qK (fst t2))) as BN.
  assert (Hr : rN g' < 4) by (unfold rN; lia).
  assert (Hg : inGZ g' (rN g', BQ (qK (fst t2)), BQ (qK (fst t2)))) by (unfold inGZ, g'; split; [reflexivity|lia]).
  destruct (Tend_ok s2 t2 true _ g' _ (H3 (rN g') Hr) HS2 Hg) as (s' & E3 & HS').
  exists g', s', (rN g'). split.
  { pose proof (pad_bound _ _ _ _ _ _ H3). unfold g'. lia. } split; [|split; [exact HS'|]].
  - rewrite vsweepY_app, E1. cbn [vsweepY vitemX vobjX vobj]. rewrite E2, E3. reflexivity.
  - intro g. rewrite !itemsV_app. cbn [itemsV objsV]. rewrite !lin3e44_reach.zeros_blank. reflexivity.
Qed.
Theorem small_full t xs ss k' hl' q' c' : cfull t xs ss = Some (k', hl', q', c') -> Forall fzI xs ->
  forall its gs s, Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) -> fitsT s (toT t) ->
  exists g' s' rho, (Z.of_N g'<=2*p4 (N.to_nat q'))%Z /\ vsweepY s (its ++ [XO (OA gs g')]) = Some s' /\ fitsT s' ((k', hl', N.to_nat q', rho), c') /\
    forall g, itemsV (its ++ [XO (OA gs g)]) 0inf = itemsV (its ++ [XO (OA gs g')]) 0inf.
Proof.
  unfold cfull. destruct (cchk t xs) as [t1|] eqn:E1; [|discriminate]. destruct (csegs t1 ss) as [t2|] eqn:E2; [|discriminate].
  intros E3 HF. exact (small_frontier _ _ _ _ _ _ _ _ _ (cchk_ok _ _ _ E1 HF) (csegs_ok _ _ _ E2) (cendF_ok _ _ _ _ _ _ E3)).
Qed.
Theorem small_fold k hl q c xs ss k0 hl0 q0 c0 : cfull4 k hl q c xs ss (k0, hl0, q0, c0) = true -> Forall fzI xs ->
  forall bp its gs s, bp < 4 -> Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) -> fitsT s ((k, hl, N.to_nat q, bp), c) ->
  exists g' s' rho c', (c0 <= c')%Z /\ (Z.of_N g'<=2*p4 (N.to_nat q0))%Z /\ vsweepY s (its ++ [XO (OA gs g')]) = Some s' /\ fitsT s' ((k0, hl0, N.to_nat q0, rho), c') /\
    forall g, itemsV (its ++ [XO (OA gs g)]) 0inf = itemsV (its ++ [XO (OA gs g')]) 0inf.
Proof.
  unfold cfull4. intros H HF bp its gs s Hb HI HG HS. rewrite forallb_forall in H.
  assert (IN : In bp [0; 1; 2; 3]) by (cbn; lia).
  destruct (cfull1_ok _ _ _ _ _ _ _ (H bp IN)) as (c' & Hc & E).
  destruct (small_full _ _ _ _ _ _ _ E HF its gs s HI HG HS) as (g' & s' & rho & Bound & E1 & F1 & E2).
  exists g', s', rho, c'. split; [exact Hc|]. split; [exact Bound|]. split; [exact E1|]. split; [exact F1|exact E2].
Qed.
End lin3e395_pad.

Module lin3f10_entry.
Import lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e37_lean lin3e83_law lin3e92_crossz
 lin3e707_token lin3e714_reserve lin3e36_res lin3e96_ind lin3e705_end lin3e56_memo lin3e72_join lin3e111_conv lin3e109_num lin3e112_join lin3e123_ea
 lin3e84_seq lin3e72_ind lin3f10_mark lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma room_arith r c z x a U :
 0<U -> 1<=r -> 0<=x -> 0<=z -> 1024*x<=z -> c*z<=U*a -> 32*U+r*U<=32*r*c ->
 z<=r*(a-32*x).
Proof.
 intros HU R X Z0 S A C.
 assert (A1:r*(c*z)<=r*(U*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (A2:(32*U+r*U)*z<=32*r*c*z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A3:r*U*(1024*x)<=r*U*z) by (apply Z.mul_le_mono_nonneg_l;nia).
 apply (Z.mul_le_mono_pos_l _ _ (32*U));[lia|]. nia.
Qed.
Theorem margin_fitsA_cap r P k q b s ca cb :
 1<=r -> 256*p4 P<=p4 q ->
 32*UU+r*UU<=32*r*ca -> 32*UU+r*UU<=32*r*cb ->
 fitsA s ((k,1%nat,q,b),ca,cb) -> lin3xs6_rel.margin r (p4 P) k 1 q b s.
Proof.
 intros R S CA CB F. destruct s as [[[j Hd] p] Iv].
 destruct F as (F & K & hd & a & c & -> & H1 & (L1 & L2) & A & C).
 pose proof F as (-> & _ & -> & _).
 split;[exact F|]. exists (Z.min a c). split.
 - cbn [Mg]. split;[exact H1|]. lia.
 - cbn [zl]. unfold keep. replace (isV k) with false by (destruct k;[reflexivity|reflexivity|contradiction]).
   pose proof UU_pos as UP. pose proof (lin3e111_conv.p4_pos q) as Q0. pose proof (lin3e111_conv.p4_pos P) as P0.
   destruct (Z.min_spec a c) as [[_ ->]|[_ ->]].
   + apply (room_arith r ca _ _ a UU);try lia;assumption.
   + apply (room_arith r cb _ _ c UU);try lia;assumption.
Qed.
Theorem margin_fitsA r P k q b s ca cb :
 1<=r<536870912 -> 256*p4 P<=p4 q ->
 32*UU+r*UU<=32*r*ca -> 32*UU+r*UU<=32*r*cb ->
 fitsA s ((k,1%nat,q,b),ca,cb) -> margin r (p4 P) k 1 q b s.
Proof. intros R S CA CB F. apply lin3xs6_rel.marginF_low;[lia|]. exact (margin_fitsA_cap r P k q b s ca cb ltac:(lia) S CA CB F). Qed.
Theorem front_fitsA X k q bp s g1 g2 :
 fitsA s ((k,1%nat,q,bp),3*2^30,2^20) -> (64<=q)%nat -> p4 q=16*X -> 2^40<=X ->
 rN g1=1%nat -> rN g2=2%nat -> 87*X-8<=4*Z.of_N g1 -> Z.of_N g1<=64*X ->
 Z.of_N g2=8*X-2 ->
 exists d,vtrain s [g1;g2]=Some d /\
  fitsA d ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454).
Proof.
 intros F Q E XL R1 R2 L1 U1 E2.
 pose proof (BQ_UU q Q) as B0. pose proof (BQ_UU (S q) ltac:(lia)) as B1.
 rewrite p4S',E in B1. rewrite E in B0. unfold UU in *.
 change (2^32) with 4294967296 in *. change (2^40) with 1099511627776 in XL.
 assert (M:Amks ((k,1%nat,q,bp),3*2^30,2^20)
   [(1%nat,Z.of_N g1,Z.of_N g1);(2%nat,Z.of_N g2,Z.of_N g2)]
   ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454)).
 { apply (Am_cons _ _ ((k,1%nat,S q,1%nat),2^31,2^20+87*2^22-1)).
   - unfold Amk. rewrite p4S',E. unfold UU.
     change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^30) with 1073741824.
     change (2^20) with 1048576. change (2^22) with 4194304.
     repeat split;try lia.
   - apply (Am_cons _ _ ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454));[|apply Am_nil].
     unfold Amk. rewrite !p4S',E. unfold UU.
     change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^25) with 33554432.
     change (2^20) with 1048576. change (2^22) with 4194304.
     repeat split;try lia. }
 destruct (Amks_ok _ _ _ M [g1;g2] s) as (d & V & D).
 - constructor;[split;[exact R1|lia]|]. constructor;[split;[exact R2|lia]|constructor].
 - exact F.
 - exists d. split;[|exact D]. specialize (V []). rewrite app_nil_r in V. exact V.
Qed.
Theorem child_entry m Fb :
 let k:=(S m+2)%nat in let i:=(i0K k+(nnL m-2))%nat in
 (4<=m)%nat -> Nat.even m=false -> leftCount m=1%nat ->
 exists d,vtrain (scE m Fb) [mark k i 3;L6K k]=Some d /\
  margin 17 (p4 (PK k)) K1 1 (PK k+4) 2 d.
Proof.
 intros k i M E L.
 destruct (last_index_odd m E L) as (X & T & _). fold k i in X,T.
 pose proof (mark_floor m M E L) as Fl. cbv zeta in Fl. fold k i in Fl.
 assert (A:(3<=k)%nat) by (unfold k;lia).
 destruct (mark_price k i 3 A ltac:(lia) X T) as ((_ & G) & R1).
 pose proof (large_scale k A) as (Q & _ & _).
 destruct (even_S m E) as [He Hm].
 destruct (re_basic (S m) (seqL m) Hm He (memo_seq_closed m))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V & _).
 assert (EQ:(4*lp (seqL m)+11-1=PK k+2)%nat) by (unfold PK,k;lia).
 pose proof (eb_start m Fb E) as S0. rewrite EQ in S0.
 assert (XL:2^40<=p4 (PK k)).
 { rewrite p4_eq. change (2^40) with (4^20). apply Z.pow_le_mono_r;unfold PK;lia. }
 assert (cap:capK k<=tokJ k i 3) by exact T.
 unfold capK in cap. rewrite p2_pow in cap.
 assert (0<2^(4*pK k+7)) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (front_fitsA (p4 (PK k)) K1 (PK k+2) _ _ (mark k i 3) (L6K k) S0
   ltac:(unfold PK;lia)) as (d & Vd & D).
 - replace (PK k+2)%nat with (S (S (PK k))) by lia. rewrite !p4S'. ring.
 - exact XL.
 - exact R1.
 - apply six_res.
 - unfold mark. lia.
 - exact G.
 - rewrite N2Z.inj_mul,LpF_eq. pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,p4S' in D.
   change (Z.of_N 6) with 6. lia.
 - exists d. rewrite EQ. split;[exact Vd|].
   replace (PK k+4)%nat with (S (S (PK k+2))) by lia.
   apply (margin_fitsA 17 (PK k) K1 _ 2 d (2^31-2^25) 399507454);
    [lia| | | |exact D].
   + replace (S (S (PK k+2))) with (S (S (S (S (PK k))))) by lia. rewrite !p4S'.
     pose proof (lin3e111_conv.p4_pos (PK k)). lia.
   + unfold UU. change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^25) with 33554432. lia.
   + unfold UU. change (2^32) with 4294967296. lia.
Qed.
End lin3f10_entry.

Module lin3e406_range.
Import lin3e51_sweepv lin3e130_ind lin3e56_memo lin3e111_item lin3e130_cy lin3e72_ind lin3e105_skel lin3e111_conv lin3e123_tg lin3e123_chk lin3e123_ea
 lin3e395_class lin3e395_pad lin3e395_five lin3e395_range lin3e406_items lin3e405_last lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition range_mod (r d:Z) m b rr P :=
 exists its hh If, rr=itemsV its 0inf /\ vsweepY (sEA m b) its=Some (KV,[hh],P,If) /\
 (hh<=1)%nat /\ (2<=P)%nat /\
 12*Z.of_nat P+3<=If+Z.of_nat hh*p4 (S P) /\
 d<=If+p4 (S P) /\ Z.of_nat (ilen its)<=65536*p4 P /\
 (Z.of_nat (ilen its)+If) mod 4=r.
Theorem marked_fold m Fb0 (xs : list itb) (ss : list sgb) (P : N) (its : list item) (gs : list N) (g : N) :
  forallb can_count xs=true -> Nat.even m = true ->
  cfull4 K1 0 (N.of_nat (S (4 * lp (seqL m) + 11))) 1000000000 xs ss (KV,1%nat,P,900000000)=true ->
  forallb (item_check P) xs=true -> forallb (segment_check P) ss=true -> limit xs ss<=65536 -> Forall fzI xs ->
  Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) -> (64 <= N.to_nat P)%nat ->
  range_mod (mark xs ss) (p4 (N.to_nat P-15)) m Fb0 (itemsV (its ++ [XO (OA gs g)]) 0inf) (N.to_nat P).
Proof.
  intros Count Em HF T U C Hfz HO HG HP. unfold range_mod.
  pose proof (ea_start m Fb0 Em) as HS. cbv zeta in HS. fold (sEA m Fb0) in HS.
  match type of HS with fitsT _ ((_, _, _, ?bx), _) => set (bp0 := bx) in * end.
  assert (Hb : (bp0 < 4)%nat) by (unfold bp0; apply bres_lt).
  rewrite <- (Nat2N.id (S (4 * lp (seqL m) + 11))) in HS.
  destruct (small_fold _ _ _ _ _ _ _ _ _ _ HF Hfz bp0 its gs (sEA m Fb0) Hb HO HG HS) as (g' & s' & rho & c' & Hc & Bound & E & HS' & EI).
  destruct (fitsT_endO s' (N.to_nat P) rho c' HS' ltac:(lia) HP) as (hh & If & -> & Hh & B1 & B2 & B3).
  exists (its ++ [XO (OA gs g')]), hh, If.
  split; [apply EI|]. split; [exact E|].
  split; [exact Hh|]. split; [lia|]. split; [exact B1|]. split.
  2: { split;[exact (combined P xs ss its gs _ HP T U C HO HG Bound)|].
       rewrite (sweep_cancel _ _ _ _ _ _ _ E). exact (span_mod _ _ _ _ Count HO HG). }
   pose proof (p4_pos (S (N.to_nat P))) as PP. destruct hh as [|[|hh]]; [| |lia]; lia.
Qed.
End lin3e406_range.

Module lin3e707_start.
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3e89_tokj lin3e92_inv lin3e707_guard lin3e707_token lin3e36_res lin3e96_ind lin3e705_end
 lin3e331_read lin3e56_memo lin3e72_ind lin3e72_join lin3e109_num lin3e123_ea lin3e130_ind lin3e707_train lin3e707_lead lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma init_margin m fb :
 let k:=S m+2 in Nat.even m=true ->
 exists b, snug k K1 0 (PK k+4) b (sEA m fb).
Proof.
 intros k E.
 pose proof (ea_start m fb E) as A. cbv zeta in A. fold (sEA m fb) in A.
 destruct (ro_basic (S m) (seqL m) ltac:(lia)
   ltac:(rewrite Nat.odd_succ;exact E) (memo_seq_closed m))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V & _).
 assert (R:S (4*lp (seqL m)+11)=PK k+4) by (unfold PK,k;lia).
 rewrite R in A.
 eexists. eapply safe_start;[exact A| |].
 - replace (PK k+4) with (S (S (S (S (PK k))))) by lia.
   rewrite !p4S'. ring.
 - pose proof (large_scale k ltac:(unfold k;lia)). lia.
Qed.
Definition front m := let k:=S m+2 in lin3e331_read.lead k (nnL m) 3 (L6K k).
End lin3e707_start.
