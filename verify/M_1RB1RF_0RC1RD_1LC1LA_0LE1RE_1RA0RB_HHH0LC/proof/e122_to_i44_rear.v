(* 10 former files, each a module of its old name. *)
From L3 Require lin3e478_seed lin3e705_end lin3e477_index.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand e56_to_e71_step b2_to_s3_walk e101_to_i18_meter e107_to_e472_return e109_to_e112_eb e111_conv_to_int
 e112_to_e216_room e12_to_e12_place e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e21_to_e196_balance
 e227_to_e373_lift e22_to_e57_ev e25_to_e67_next e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e453_to_e453_pinch e56_to_e84_odd
 e63_to_e72_lev e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range lin3e94_trunc lin3e108_l1s
 e93_to_e191_boundary e94_to_e109_gh e98_to_e106_ev e9_to_e16_pi r_to_t_count c1_to_s8_bor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e395_band.
(* The register that wakes at the end of a level stays below the common bound. *)
Import lin3e112_join lin3e56_memo lin3e72_ind lin3e72_join lin3e109_num lin3e109_alt lin3e106_ev lin3e69_seq lin3i18_meter.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lp.
Lemma wake_cap m : wakeCost m<=startCap m.
Proof.
 set (l:=seqL m). set (k:=S m).
 assert (Hm:(1<=k)%nat) by (unfold k;lia).
 pose proof (seq_level m) as HL. fold k l in HL.
 destruct (level_size k l Hm HL) as (Pa & _ & _ & _ & _ & _ & P & _).
 pose proof (lev_am k l Hm HL) as A.
 destruct (level_ratio k l Hm HL) as (_ & (_ & Hg) & _ & _ & (_ & Hh) & _).
 pose proof (ClE_cap k l Hm HL) as Cap. rewrite lin3e69_step.FF_P4 in Cap.
 unfold wakeCost. fold k l. set (p:=lp l) in *.
 set (w:=4^(4*Z.of_nat p)).
 assert (W1:Z.of_nat p<=w).
 { apply Z.le_trans with (4^Z.of_nat p); [apply Z.lt_le_incl,Z.pow_gt_lin_r;lia|apply Z.pow_le_mono_r;lia]. }
 assert (W3:4^Z.of_nat p*4^Z.of_nat p<=w) by (rewrite <-Z.pow_add_r by lia; apply Z.pow_le_mono_r;lia).
 assert (W5:4^Z.of_nat (4*p+11)=4194304*w).
 { change 4194304 with (4^11). unfold w. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (W6:4^60*w<=startCap m).
 { unfold w,startCap. fold l p. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 rewrite W5 in Hh,Hg. clear - Cap Hh Hg W1 W3 W6 A Pa. lia.
Qed.
End lin3e395_band.

Module lin3i03_meter.
(* The step of the metered routes (pinch, fold, line) is the step of the child: the run and the length law.  The names below are other names of lin3f79_base's. *)
Import Individual62 lin3r_rules lin3e96_ind lin3e608_fold lin3e758_meter lin3e93_sweep.
Local Open Scope nat_scope.
Notation StepM := lin3f79_base.StepOKL.
Notation StepM_trans := lin3f79_base.StepOKL_trans.
Lemma met_run M n s obj len e W G t r : StepM s obj len e -> Rep s W G -> meter M s W G t ->
 exists W' G' t',Rep e W' G' /\ cfgS s W (Lpin n) t ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS e W' (Lpin n) t' ([S0]^^(N.to_nat G') *> r) /\ meter M e W' G' t'.
Proof.
 intros St Rp Mt. pose proof (lin3f79_base.StepOKL_law _ _ _ _ _ _ St Rp) as L. destruct (lin3f79_base.step_run _ _ _ _ _ _ St Rp (Lpin n) t r) as (W' & G' & t' & Rp' & X & Eq).
 exists W',G',t'. exact (conj Rp' (conj X (meter_move _ _ _ _ _ _ _ _ _ _ Mt L Eq))).
Qed.
Definition metAt (M:Z) (n:nat) (P:sst->Prop) (obj:side->side) (c:Q*tape) : Prop :=
 exists s W G t, P s /\ Rep s W G /\ c=counted n s W G t obj /\ meter M s W G t.
Lemma met_weaken M n (P Q:sst->Prop) obj c : (forall s,P s -> Q s) -> metAt M n P obj c -> metAt M n Q obj c.
Proof. intros H (s & W & G & t & A & B). exists s,W,G,t. exact (conj (H s A) B). Qed.
Theorem met_step M n (P Q:sst->Prop) (obj obj2:side->side) c :
 (forall s,P s -> lin3f79_base.reads_to s (obj 0inf) (obj2 0inf) Q) ->
 metAt M n P obj c -> exists dst,c -[tm]->* dst /\ metAt M n Q obj2 dst.
Proof.
 intros H (s & W & G & t & A & Rp & -> & Mt). destruct (H s A) as (o & len & e & St & E & Qe).
 destruct (met_run M n s o len e W G t (obj2 0inf) St Rp Mt) as (W' & G' & t' & Rp' & X & Mt').
 unfold counted. rewrite E. eexists. split;[exact X|].
 exists e,W',G',t'. exact (conj Qe (conj Rp' (conj eq_refl Mt'))).
Qed.
(* The bound with which the pinch, the fold and the line start. *)
Notation metS n := (metAt (lin3i18_meter.startCap n) n).
End lin3i03_meter.

Module lin3e123_ea.
Import lin3c1_entry lin3e56_memo lin3e72_ind lin3e17_any lin3e84_seq lin3e93_sweep lin3b1_jump lin3s7_blk lin3e112_cls lin3e112_join lin3e123_tg.
Local Open Scope Z_scope.
Lemma lp_seq_ge m : (14 <= lp (seqL m))%nat.
Proof. induction m as [|m IH]; [vm_compute; repeat constructor|]. rewrite lp_S. lia. Qed.
(* The child starts in the upper quarter of its range. *)
Lemma eb_start m : Nat.even m = false -> let q := (qE m - 1)%nat in let I := Ew (WcE m) - Z.of_nat (GE m) in
  3 * p4 q <= I /\ 1024 * I <= 4095 * p4 q.
Proof.
  intro Em. destruct (seq_ratio m) as (Q0 & _ & _ & (I0 & _) & _ & Rg). rewrite (proj1 (even_S m Em)) in Rg.
  pose proof (lp_seq_ge m) as HL.
  set (q := qE m) in *. set (P := (q - 1)%nat).
  assert (Hq : (64 <= q)%nat) by (unfold q; lia).
  set (rho := (LpN P - 4)%N).
  assert (H5 : (5 <= LpN P)%N) by (rewrite LpN_eq; pose proof (lin3c1_entry.Lp_ge5 P ltac:(unfold P; lia)); lia).
  assert (Hr : (rho < LpN P)%N) by (unfold rho; lia).
  pose proof (lin3e15_psi.idx3 (blkN P rho) (lin3e17_word.okG_fex _ (lin3s7_blk.blk_okG P rho Hr))) as E3.
  rewrite (lin3s7_blk.idx_blkN P rho Hr), blkN_length in E3.
  pose proof (lin3s9_fresh.cellsW_le (blkN P rho)) as C3. rewrite blkN_length in C3.
  pose proof (lin3e17_law.LpN_Z P) as EL. replace (S P) with q in EL by (unfold P; lia).
  pose proof (lin3e112_eb.hcost_le4 q ltac:(lia)) as Hhc.
  assert (EZ : 4 * p4 P = 4 ^ Z.of_nat q) by (rewrite <- lin3e93_sweep.fourS, p4_eq; f_equal; unfold P; lia).
  pose proof (BQ_small q ltac:(lia)) as BU. pose proof (BQ_ge q) as BG. rewrite p4_eq in BU.
  set (hh := hE m) in *. set (II := IE m) in *.
  cbv zeta. fold q hh II. fold P. lia.
Qed.
End lin3e123_ea.

Module lin3e707_lead.
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e478_ratio.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma price_fit k i a x :
 3<=k -> (x=pK k+6-4*Z.of_nat i)%Z -> expOK i (a+2) ->
 bracket (cqK k) x a -> (capK k<=tokJ k i (a+2))%Z.
Proof.
 intros K L E (X & T & _).
 apply (proj2 (cross_Y k K i (a+2) E)).
 unfold Yq. rewrite p2_pow.
 replace (a+2-2) with a by lia.
 set (e:=(4*Z.of_nat i-6-8*Z.of_nat a)%Z).
 assert (A:(0<=e)%Z) by (unfold expOK in *;unfold e;lia).
 replace (5*(1479*cqK k*1021^Z.of_nat a*2^e))%Z with (price (cqK k) a*2^e)%Z by (unfold price;ring).
 replace (2^pK k)%Z with (limit x a*2^e)%Z.
 - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|exact T].
 - unfold limit. rewrite <-Z.pow_add_r by (unfold e in *;lia). f_equal. unfold e. lia.
Qed.
(* The last marker depends only on parity and the number of pairs
   left. The two choices of l cover the fold, child and pinch. *)
Import lin3e478_seed.
Lemma last_mark m l :
 let k:=S m+2 in let i:=(listEnd k-(l+1)) in
 let a:=if Nat.even m then 2*l else 2*l-1 in
 1<=l<=2 ->
 expOK i (a+2) /\ (capK k<=tokJ k i (a+2))%Z.
Proof.
 intros k i a L.
 pose proof (lin3e78_old.list_long k ltac:(unfold k;lia)) as N.
 assert (X:expOK i (a+2)) by (unfold expOK,a,i;destruct (Nat.even m);lia).
 pose proof (lin3e368_origin.list_length false m) as H. rewrite lin3e368_origin.list_count in H. fold k in H.
 set (y:=((if Nat.even m then 19 else 17)+4*Z.of_nat l)%Z).
 assert (A:(start_at k y=pK k+6-4*Z.of_nat i)%Z).
 { unfold start_at,y,i. destruct (Nat.even m);lia. }
 split;[exact X|]. apply (price_fit k i a (start_at k y) ltac:(unfold k;lia) A X).
 apply seed_bracket;[unfold k;lia|]. unfold a,y. destruct (Nat.even m);lia.
Qed.
End lin3e707_lead.

Module lin3e707_start.
Import lin3e112_cls lin3e105_skel lin3e111_marg lin3e35_kap lin3e37_lean lin3e714_reserve lin3e56_memo lin3e72_ind lin3e72_join lin3e130_ind
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* A fold starts with the reserve that its route uses. *)
Lemma init_margin m :
 let k:=S m+2 in Nat.even m=true ->
 exists b, margin lin3xs6_rel.entry (p4 (PK k)) K1 0 (PK k+4) b (sEA m).
Proof.
 intros k E. pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) (seq_level m)) as V.
 assert (R:S (4*lp (seqL m)+11)=PK k+4) by (unfold PK,k;lia).
 assert (EX:p4 (4*lp (seqL m)+12)=(256*p4 (PK k))%Z).
 { replace (4*lp (seqL m)+12) with (S (S (S (S (PK k))))) by lia. rewrite !lin3e93_sweep.fourS. ring. }
 destruct (seq_ratio m) as (_ & _ & _ & _ & _ & Rg). cbv zeta in Rg.
 rewrite Nat.even_succ,<-Nat.negb_even,E in Rg. cbn [negb] in Rg.
 assert (ED:(4*4^Z.of_nat (4*lp (seqL m)+11)=256*p4 (PK k))%Z) by (rewrite <-EX,<-p4_eq,<-lin3e93_sweep.fourS;f_equal;lia).
 rewrite ED in Rg. exists (bres (4*IE m+28-hE m)). unfold sEA. rewrite <-R in *. apply lin3xs6_rel.marginF_low;[discriminate|]. unfold lin3xs6_rel.entry. split.
 - unfold fits. repeat split. left. split;[apply bres_lt|reflexivity].
 - exists (4*IE m+28-hE m-2*(256*p4 (PK k)))%Z. replace (S (4*lp (seqL m)+11)) with (4*lp (seqL m)+12) by lia.
   unfold Mg,zl. rewrite EX. change (lin3xs6_rel.keep K1 (p4 (PK k))) with (32*p4 (PK k))%Z. lia.
Qed.
Definition front m := let k:=S m+2 in lin3e109_gh.lead k 3 (L6K k).
End lin3e707_start.

Module lin3e452_place.
Import lin3b1_jump lin3k_phi lin3e83_law lin3e92_inv lin3r_rules lin3r_round lin3b2_rle lin3e35_kap lin3e9_inv lin3e9_unit lin3e12_place
 lin3e89_climb lin3e89_tokj lin3e94_trunc lin3e108_l1s lin3e451_pairs lin3e37_lean lin3e35_cst lin3d25_train lin3d28_dd.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Definition remaining_side i t Gx R := trailR (GsT ka i t Gx) (den R 0inf).
Theorem zero_pair a t Gx R l c :
 lin3e78_old.fits ka (S a) ->
 let i:=(a-2)%nat in
 tokJ ka a 2<=14 ->
 TrS ka a t Gx R (residual ka a 2 l) c ->
 exists g,3*Z.of_nat g=14-tokJ ka a 2 /\
  c -[tm]->+ lin3t_round.CHr l (btoks [Z.to_N (tok1 ka a)]) [Tp] (openTrain Long (PK ka) g (remaining_side i t Gx R)).
Proof.
 intros Fa i T Start. destruct (TrS_exp ka K _ _ _ _ _ _ Start) as [A E]. pose proof (proj1 Start) as T1. fold i in E.
 pose proof (lin3e94_end.trs_chr ka a K ltac:(unfold lin3e78_old.fits in *;lia) t Gx R _ c Start) as Back.
 fold i in Back. change (trailR _ _) with (remaining_side i t Gx R) in Back.
 destruct (pair_turn ka K a Fa) as (s & n & e & S1 & _ & Fee & Tok & Go).
 pose proof (tok2_alg ka i K) as Q. rewrite <- (KR_val ka K) in Q.
 replace (i+2)%nat with a%nat in * by (unfold i;lia).
 pose proof (tok_div3 ka K a 2 ltac:(unfold expOK in *;lia)) as D.
 pose proof (K14 ka K) as L. change (KR (PK ka)+6-3*UKKv ka=14) in L.
 assert (Uk:UKKv ka=8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4) by exact (UK_K ka K).
 pose proof (LpN_lin (PK ka)) as Big.
 set (g:=Z.to_nat (remT ka a 2-UKKv ka)).
 set (G:=(N.to_nat (bOf (S (PK ka)) s)+Z.to_nat (UKKv ka)+g)%nat).
 pose proof (places_K ka s (N.of_nat G) g K S1 ltac:(unfold G;lia)) as Pl.
 pose proof (Go l G (remaining_side i t Gx R)) as Turn.
 replace (Z.to_nat (Z.of_nat G+Z.of_N e-4+room_at ka a)) with (Z.to_nat (tok1 ka i-2)) in Turn by (unfold G,g;lia).
 pose proof (e12_place (PK ka) s n _ _ l (remaining_side i t Gx R) ltac:(unfold PK;lia) Pl) as Place.
 rewrite !Nat2N.id in Place.
 exists g. split.
 { unfold g. lia. }
 refine (evstep_progress_trans _ _ _ _ Back _). refine (progress_trans _ _ _ _ Turn _). cbn [btoks flat_map app].
 replace (N.to_nat (Z.to_N (tok1 ka a))) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
 replace (6*Lp (PK ka)+2)%nat with (S (S (6*Lp (PK ka)))) in Place by lia. exact Place.
Qed.
End EndPair.
End lin3e452_place.

Module lin3e455_front.
Import lin3e35_kap lin3e83_law lin3e96_ind lin3e94_trunc lin3e451_pairs lin3e25_body lin3e112_join lin3e140_dth lin3e196_num lin3e107_cfold
 lin3i18_meter lin3e453_pinch lin3e452_place lin3e93_sweep lin3e140_gap lin3d25_train lin3d28_dd.
Local Open Scope Z_scope.
(* The last pair leaves one entry. The register that reads it dies in the
   gap behind it, and the left end starts the next one in front of what
   the dead register left. *)
Theorem zero_to_start m t Gx R c :
 let ka:=(S m+2)%nat in let a:=(listEnd ka-1)%nat in
 Nat.odd m=true -> tokJ ka a 2<=14 ->
 TrS ka a t Gx R (residual ka a 2 (Lres m)) c ->
 exists g h I W G n,3*Z.of_nat g=14-tokJ ka a 2 /\ deadGap m (Z.of_nat h) /\ scale m^2<=3*I<=2*scale m^2 /\
  Rep (K1,[0%nat],sizeC m,I) W G /\ Z.of_nat (n+clS (K1,[0%nat],sizeC m,I) W+N.to_nat G)<=startCap m /\
  c -[lin3r_rules.tm]->+ cfgS (K1,[0%nat],sizeC m,I) W (Lpin m) n
   ([S0]^^(N.to_nat G) *> train Short (qS m) h (train Long (S (PK ka)) g (remaining_side ka (a-2) t Gx R))).
Proof.
 intros ka a O T Start. assert (K:(3<=ka)%nat) by (unfold ka;lia). pose proof (lin3e78_old.list_long ka K) as Many.
 destruct (zero_pair ka K a t Gx R (Lres m) c (proj2 (lin3e78_old.fits_iff ka (S a) K) ltac:(unfold a;lia)) T Start) as (g & D & P).
 set (r:=train Long (S (PK ka)) g (remaining_side ka (a-2) t Gx R)).
 destruct (pinch_one m g (remaining_side ka (a-2) t Gx R) O) as (b & h & Hb & Hh & Die). fold ka in Die. fold r in Die.
 assert (F:Fin (openTrain Short (qS m-1) h r)).
 { apply Fin_open,Fin_train. unfold remaining_side. apply Fin_trailR,Fin_den. }
 destruct (pinch_rep m b _ O F Hb) as (I & W & n & G & HI & HR & EC & Run). rewrite open_train in Run by (unfold qS;lia).
 exists g,h,I,W,G,n. repeat (split;[assumption|]). exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Die Run)).
Qed.
End lin3e455_front.

Module lin3i05_law.
Import lin3e221_loop lin3e137_cnt lin3e705_end.
Local Open Scope nat_scope.
(* The residue r of the level gives the parity of the next level and the number of gaps, one or two, left at the end of the level's own list. On a line (o) the list is one gap shorter. *)
Lemma left_count o n r : level n mod 4=r -> Nat.even (S n)=Nat.odd r /\ leftCountO o (S n)=if xorb o ((r =? 1) || (r =? 2)) then 2 else 1.
Proof.
 assert (R:level n mod 4=(S n mod 4+3) mod 4) by (rewrite Nat.Div0.add_mod_idemp_l;f_equal;unfold level;lia).
 assert (C:Nat.even (cntA (S n) o)=xorb o (2 <=? S n mod 4)).
 { pose proof (cnt_par (S n)) as C. destruct o;[|exact C]. rewrite irr_less,Nat.even_succ in C. rewrite <-Nat.negb_odd,C. reflexivity. }
 pose proof (Nat.mod_upper_bound (S n) 4 ltac:(lia)) as B. intros <-. unfold leftCountO. rewrite C,R.
 rewrite (Nat.div_mod_eq (S n) 4) at 1. rewrite Nat.even_add,Nat.even_mul. clear - B.
 destruct (S n mod 4) as [|[|[|[|k]]]];[..|lia];split;reflexivity.
Qed.
End lin3i05_law.

Module lin3f10_entry.
Import lin3f79_train lin3e112_cls lin3e17_any lin3e105_skel lin3e111_marg lin3e123_tg lin3e35_kap lin3e35_hcr lin3e37_lean lin3e707_token
 lin3e714_reserve lin3e72_join lin3e112_join lin3e123_ea lin3e72_ind lin3e707_lead lin3e83_law lin3e92_inv lin3e92_crossz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem child_entry m :
 let k:=(S m+2)%nat in let i:=(listEnd k-2)%nat in
 Nat.even m=false ->
 exists d,Train (scE m) [mark k i 3;L6K k] d /\
  margin lin3xs6_rel.entry (p4 (PK k)) K1 1 (PK k+4) 2 d.
Proof.
 intros k i E.
 pose proof (last_mark m 1 ltac:(lia)) as L. cbv zeta in L. rewrite E in L. change (expOK i 3 /\ capK k<=tokJ k i 3) in L. destruct L as (X & T).
 assert (A:(3<=k)%nat) by (unfold k;lia).
 destruct (mark_price k i 3 A X T) as (_ & G). rewrite capK_L in T by exact A.
 pose proof (large_scale k A) as (Q & _ & _).
 pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) (seq_level m)) as V.
 assert (EQ:(qE m-1=PK k+2)%nat) by (unfold PK,k;lia).
 destruct (eb_start m E) as (I1 & I2). set (I:=Ew (WcE m)-Z.of_nat (GE m)) in *. clearbody I. rewrite EQ in *.
 set (X0:=p4 (PK k)) in *. assert (Eq2:p4 (PK k+2)=16*X0).
 { replace (PK k+2)%nat with (S (S (PK k))) by lia. rewrite !lin3e93_sweep.fourS. unfold X0. ring. }
 assert (XL:4^20<=X0) by (unfold X0;rewrite p4_eq;apply Z.pow_le_mono_r;unfold PK;lia). change (4^20) with 1099511627776 in XL.
 pose proof (BQ_small (PK k+2) ltac:(unfold PK;lia)) as B0. pose proof (BQ_small (S (PK k+2)) ltac:(unfold PK;lia)) as B1.
 rewrite lin3e93_sweep.fourS in B1. rewrite Eq2 in *.
 assert (H1:8*X0+25<=Z.of_N (mark k i 3)<=64*X0).
 { pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,lin3e93_sweep.fourS in D. fold X0 in D. unfold mark in *. fold X0 in G. lia. }
 assert (H2:Z.of_N (L6K k)=8*X0-2).
 { rewrite N2Z.inj_mul. pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,lin3e93_sweep.fourS in D. fold X0 in D.
   change (Z.of_N 6) with 6. lia. }
 destruct (lin3e714_step.mark_K1 (PK k+2) I (mark k i 3) ltac:(rewrite Eq2;lia) ltac:(lia)) as (c1 & C1 & D1 & V1).
 destruct (lin3e714_step.mark_K1 (S (PK k+2)) (4*I+c1-Z.of_N (mark k i 3)) (L6K k) ltac:(rewrite lin3e93_sweep.fourS,Eq2;lia) ltac:(lia)) as (c2 & C2 & D2 & V2).
 eexists. split;[exact (train_cons _ _ _ _ _ V1 (train_one _ _ _ V2))|].
 replace (PK k+4)%nat with (S (S (PK k+2))) by lia. apply lin3xs6_rel.marginF_low;[discriminate|]. unfold lin3xs6_rel.entry. split.
 - unfold fits. repeat split. left. split;[lia|]. unfold bres. lia.
 - exists (40*X0). unfold Mg,zl. rewrite !lin3e93_sweep.fourS,Eq2. change (lin3xs6_rel.keep K1 X0) with (32*X0). lia.
Qed.
End lin3f10_entry.

Module lin3i44_rear.
Import lin3e216_room lin3e727_six lin3b2_rle lin3e758_meter lin3e93_sweep lin3i03_meter.
Local Open Scope nat_scope.
Local Opaque p4.
Theorem met_releaseR r e M n P q b (R:list run) c :
 (1<=r)%Z -> q+16<=e -> (M<=p4 (e-7))%Z ->
 metAt M n (fun s=>funding r false P q b s) (den R) c ->
 exists s W G t,funding r false P q b s /\ Rep s W G /\
 c=lin3e608_fold.counted n s W G t (den R) /\
 (Z.of_nat (lin3e757_bound.span s W G t)<=p4 (e-5))%Z.
Proof.
 intros Rr L U (s & W & G & t & H & A & E & X).
 exists s,W,G,t. refine (conj H (conj A (conj E _))).
 destruct s as [[[k hd] u] I]. destruct (funded_low _ _ _ _ _ _ Rr H) as [D J]. cbn [lin3f79_pot.szS lin3f79_pot.ivS] in D,J. subst u.
 pose proof (lin3f79_pot.phi_le k hd q I (proj1 (lin3f79_pot.rep_up _ _ _ _ _ _ A))) as Ph.
 unfold meter in X. cbn [lin3f79_pot.ivS] in X.
 pose proof (compare_p4 (q+9) (e-7) ltac:(lia)) as Y. rewrite lin3e93_sweep.p4plus in Y. change (p4 9) with 262144%Z in Y.
 replace (e-5) with (S (S (e-7))) by lia. rewrite !fourS. pose proof (lin3e93_sweep.four_pos q). lia.
Qed.
End lin3i44_rear.
