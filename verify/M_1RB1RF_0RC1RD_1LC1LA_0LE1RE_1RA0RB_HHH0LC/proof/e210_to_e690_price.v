(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e111_to_e111_item
 e115_to_e211_gate e126_to_e133_vlife e126_to_e402_gate e12_to_e12_place e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl
 e21_to_e196_balance e27_to_e38_up e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e485_to_e493_digits e50_to_e87_run
 e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e212_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e210_pair.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e17_law lin3c3_marker
 lin3e197_turn lin3e93_sweep lin3e205_turn lin3e38_lvk lin3e203_ret lin3e209_supply lin3e36_resK lin3e89_arr lin3e89_pop.
Local Open Scope nat_scope.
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
 unfold power in *.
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
Import Individual62 lin3r_rules lin3k_phi lin3e35_kap lin3e36_res lin3e17_val lin3e17_law lin3c3_marker lin3e12_place lin3e38_lvk lin3e203_ret
 lin3e209_supply lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e89_climb lin3e115_entry lin3e211_gate lin3e212_merge lin3e83_law lin3e9_inv
 lin3e93_sweep.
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
Import Individual62 lin3r_rules lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3b1_jump lin3e136_gap lin3s7_blk lin3e197_turn lin3e209_supply lin3e89_pop
 lin3e115_entry lin3e212_merge lin3e83_law lin3e9_unit lin3e20_zone lin3e35_wok lin3e94_reg lin3e115_e2 lin3e212_place lin3e92_inv lin3e92_crossz
 lin3e27_merge lin3e93_sweep.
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
End lin3e212_short.

Module lin3e212_edge.
Import lin3e26_step lin3e92_inv lin3r_rules lin3t_round lin3b1_jump lin3e212_short lin3e212_merge lin3e35_kap lin3e20_zone lin3e115_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition family ka := FE (PEof (PK ka)) tE.
Definition margin ka a v :=
 (lin3e212_merge.debit (PK ka) (remT ka (i6K ka a) 2) - Z.of_N (avail ka a v))%Z.
Lemma single_limit F j : famOK F -> (1<=j<=maxSN F)%N -> (usedFN F j 1<=4)%N.
Proof.
 intros K [A B]. rewrite <- (N2Nat.id j),maxSN_eq in B.
 pose proof (usedF_le4 F (N.to_nat j) K ltac:(lia) 1 ltac:(lia)) as L.
 pose proof (usedFN_eq F (N.to_nat j) 1) as E. rewrite N2Nat.id in E.
 change (N.of_nat 1) with 1%N in E. lia.
Qed.
End lin3e212_edge.

Module lin3e213_contact.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round lin3s7_blk lin3e107_cfold
 lin3r19_jump lin3e9_unit lin3e190_merge lin3e194_cut.
Local Open Scope nat_scope.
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
(* Keep the whole register, including its actual gap, when handing
   it to the next word. Neither the word nor the next step needs a
   canonical representative for that gap. *)
Definition holding s B l r c :=
 exists W G n, Rep s W G /\ n+clS s W+N.to_nat G=B /\
 c=cfgS s W l n ([S0]^^(N.to_nat G) *> r).
Lemma merge_holds q I B W n g l r :
 data KE [] q I B W n g -> holding (KE,[],q,I) B l r (packet KE [] W l n g r).
Proof.
 intros (X & _ & L & _ & E & M). exists W,(N.of_nat g),n.
 split;[|rewrite Nat2N.id;exact (conj M eq_refl)].
 split;[exact X|]. split;[exact L|]. split;[reflexivity|].
 unfold Eh. change (hv []) with 0%Z. lia.
Qed.
Lemma pass_word s word len s' B l r c :
 StepOKC s word len s' -> holding s B l (word r) c ->
 exists dst, c -[tm]->* dst /\ holding s' (B+len) l r dst.
Proof.
 intros Run (W & G & n & R & <- & ->).
 destruct (Run W G R l n r) as (X & T & m & A & P & E).
 eexists. split;[exact P|]. exists X,T,m. exact (conj A (conj E eq_refl)).
Qed.
Lemma point_holds q d B l r :
 1<=q -> ready q d B ->
 holding (KE,[],q,value q d) B l r (point q d B l r).
Proof.
 intros Q (A & _ & M).
 destruct (expose q _ _ _ Q A) as (W & R & E & Eq).
 exists W,(N.of_nat (atH q d)),(counter q d B). split;[exact R|].
 rewrite Nat2N.id. cbn [clS]. rewrite E. exact (conj M (Eq l _ r)).
Qed.
End lin3e213_contact.

Module lin3e213_train.
Import lin3e17_val lin3e51_wake lin3e116_abs lin3r_rules lin3k_phi lin3b1_jump lin3d25_train lin3e93_sweep lin3e107_cfold lin3e136_gap lin3e213_contact
 lin3e38_lvk.
Local Open Scope nat_scope.
Definition gap p := 6*Lp p.
Lemma fourS p : p4 (S p)=(4*p4 p)%Z.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma four_pos p : (0 < p4 p)%Z.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma gapZ p : Z.of_nat (gap p)=(2*p4 (S p)-2)%Z.
Proof. unfold gap. rewrite p4_Lp. lia. Qed.
Definition trainMass p := tlenN (dtsN p).
Lemma trainMassS p : trainMass (S p) = 6+gap p+trainMass p.
Proof.
 unfold trainMass,gap. rewrite dtsN_S. cbn [tlenN].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Lemma mass_formula p :
 (3*Z.of_nat (trainMass p)=8*(p4 p-1)+12*Z.of_nat p)%Z.
Proof.
 induction p as [|p IH];[reflexivity|].
 rewrite trainMassS,fourS. pose proof (gapZ p) as G. rewrite fourS in G. lia.
Qed.
Lemma trv_formula p : forall I,
 (15*trv p I=15*p4 p*(I+2)-8*p4 p*p4 p-22)%Z.
Proof.
 intro I. rewrite trv_closed,p4_eq.
 change 16%Z with (4*4)%Z. rewrite Z.pow_mul_l. ring.
Qed.
(* A single train transfers an entire register to the next object.
   Reaching the last marker and preserving credit there are the same
   calculation for both head positions. *)
Lemma train_bound q p I :
 (p4 p+16*Z.of_nat q+24<=I)%Z ->
 (p4 0+16*Z.of_nat (p+q)+24<=trv p I)%Z.
Proof.
 intro H. pose proof (trv_formula p I).
 assert (A:(Z.of_nat p+1<=p4 p)%Z).
 { clear. induction p as [|p IH];[reflexivity|]. rewrite fourS. lia. }
 change (p4 0) with 1%Z. nia.
Qed.
Definition trainEnd Hd z V amount l r c :=
 bres V=2 /\ (p4 0+16*Z.of_nat z+24<=V)%Z /\
 holding (KE,Hd,z,V) amount l r c.
Theorem through_KE Hd q p I B l r c :
 (p4 p+16*Z.of_nat q+24<=I)%Z -> 16*q+24<=gap (p-1) ->
 holding (KE,Hd,q,I) B l (trainR (dts p) r) c ->
 exists dst, c -[tm]->* dst /\
 trainEnd Hd (p+q) (trv p I) (B+trainMass p) l r dst.
Proof.
 intros H G R. destruct p as [|p];[change (16*q+24<=6) in G;lia|].
 replace (S p-1) with p in G by lia.
 pose proof (train_bound _ _ _ H) as U.
 assert (A:ordinary KE q I (S p)).
 { left. split;[reflexivity|]. right. rewrite <-p4_eq. pose proof (gapZ p). lia. }
 pose proof (train_ends _ Hd _ _ _ A ltac:(pose proof (four_pos 0);lia)) as T.
 pose proof (vtrainC_ok _ _ _ T) as Run. rewrite dts_dtsN in Run.
 destruct (pass_word _ _ _ _ _ _ _ _ Run R) as (dst & P & Out).
 exists dst. exact (conj P (conj (bres_trv p I) (conj U Out))).
Qed.
Definition trainOut q p d := trv p (value q d).
Definition tailState q p d B l r c :=
 trainEnd [] (p+q) (trainOut q p d) (B+trainMass p) l r c.
Lemma run_markers q p d B l s :
 5<=p -> p+3<=q<=3*p ->
 (p4 q<=2*d \/ p4 q-3*p4 (S p)<d)%Z -> ready q d B ->
 exists last,point q d B l (trainR (dts p) s) -[tm]->* last /\
    tailState q p d B l s last.
Proof.
 intros P Q L R.
 assert (Scale:(p4 (S (S (S p)))<=p4 q)%Z)
   by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 rewrite !fourS in Scale. rewrite fourS in L. pose proof (base_range q).
 pose proof (lin3e38_lvk.p4_lin p P) as T. rewrite <-p4_eq in T.
 pose proof (gapZ (p-1)) as Y. replace (S (p-1)) with p in Y by lia.
 refine (through_KE [] q p (value q d) B l s _ _ _ (point_holds q d B l _ ltac:(lia) R)).
 - unfold value. lia.
 - lia.
Qed.
End lin3e213_train.

Module lin3e213_pair.
Import lin3e51_wake lin3r_rules lin3r_round lin3d25_train lin3c3_marker lin3e190_merge lin3e212_edge lin3e126_dv lin3e35_kap lin3e36_res lin3e20_zone
 lin3e115_entry lin3e209_supply lin3e212_short lin3e203_ret.
Local Open Scope nat_scope.
Definition sizeM ka := PEof (PK ka).
Definition countT ka := tsize (P0K ka).
Definition firstT ka := countT ka-1.
Definition total ka a v rho n :=
 mass (family ka) rho (N.to_nat n) (N.to_nat (avail ka a v)).
Lemma ranges ka : 3<=ka ->
 countT ka=S (firstT ka) /\ 5<=countT ka /\
 countT ka+3<=sizeM ka<=2*countT ka.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 unfold firstT,countT,tsize,sizeM,PEof,PK. lia.
Qed.
Import lin3e83_law lin3e9_inv.
Definition waiting ka a l := ls l (btoks [Z.to_N (tok1 ka (i6K ka a))]).
Definition endpart y r := Dv *> [S0]^^y *> r.
Lemma split_train t y r : 1<=t ->
 mk6 *> end_train t y r = trainR (dts t) (endpart y r).
Proof.
 destruct t as [|t];[lia|]. intros _. unfold end_train. replace (S t-1) with t by lia. reflexivity.
Qed.
End lin3e213_pair.

Module lin3e214_end.
Import lin3r_rules lin3e82_word lin3e107_cfold lin3e212_edge lin3e213_contact lin3e213_train lin3e35_kap lin3e36_res lin3e115_entry lin3e212_merge
 lin3e212_short lin3e213_pair lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e94_reg lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high ka a v : (3<=ka)%nat -> EntryOKb ka a=true ->
 3*value (sizeM ka) (margin ka a v) <= 5*p4 (sizeM ka).
Proof.
 intros K G. destruct (tests _ _ K G) as (_ & _ & _ & B & _).
 set (P:=PK ka) in *. set (r:=remT ka (i6K ka a) 2).
 assert (R:4*r<=4^Z.of_nat P).
 { unfold r,remT. fold P. unfold bandT in B. fold P in B. lia. }
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling P (szPL ka 0 K) r ltac:(unfold P,PK;lia) R) as L.
 pose proof (base_range (sizeM ka)).
 unfold value,margin,debit. fold P r.
 unfold sizeM in *. unfold P in *. rewrite p4_eq. lia.
Qed.
Lemma scale_square p : (10<=p)%nat ->
 1000*(Z.of_nat p+1)*(Z.of_nat p+1)<=p4 p.
Proof.
 induction p as [|p IH];intro P;[lia|].
 destruct (Nat.eq_dec 10 (S p)) as [E|E].
 - rewrite <-E. vm_compute. discriminate.
 - rewrite fourS,Nat2Z.inj_succ. specialize (IH ltac:(lia)). nia.
Qed.
Lemma p4plus p q : p4 (p+q)=p4 p*p4 q.
Proof. rewrite !p4_eq, Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Definition toll z := 4*(mdeZ (Z.of_nat z)+1)+32*Z.of_nat z+40.
Definition dvValue z V := -8*V-16+16*p4 z.
Lemma price p q : (10<=p /\ p<=q<=3*p)%nat ->
 toll (p+q)+16<=p4 p /\ p4 p<=p4 (p+q).
Proof.
 intros (A & B). split.
 - pose proof (scale_square _ A). unfold toll,mdeZ. rewrite Nat2Z.inj_add. nia.
 - rewrite !p4_eq. apply Z.pow_le_mono_r;lia.
Qed.
Lemma upper q p d : (10<=p /\ p<=q<=3*p)%nat ->
 3*value q d <= 5*p4 q ->
 3*(trainOut q p d+2) <= 5*p4 (p+q).
Proof.
 intros (A & B) H. unfold trainOut.
 pose proof (trv_formula p (value q d)).
 pose proof (scale_square _ A).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) H).
 rewrite p4plus. nia.
Qed.
Definition nextV z V y := dvValue z V-Z.of_nat y.
Lemma dvSelect z V y : (1<=z)%nat -> bres V=2%nat -> 2<=V -> 3*(V+2)<=5*p4 z -> toll z+16<=p4 z -> toll z<=Z.of_nat y ->
 vendV (KE,[],z,V) (N.of_nat y) = Some (KE,[0%nat],S z,nextV z V y).
Proof.
 intros A R H U P Y. unfold vendV,lval. rewrite R,nat_N_Z. change (hv []) with 0. unfold toll in P,Y. unfold nextV,dvValue.
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
Local Open Scope nat_scope.
Definition passed q p d B l y r c :=
 let z:=p+q in let V:=trainOut q p d in
 let s:=(KE,[0],S z,nextV z V y) in
 exists W G n, Rep s W G /\
 n+cl KE [0] W+N.to_nat G=B+trainMass p+(10+y) /\
 c=cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> r).
Theorem cross_dv q p d B l y r last :
 10<=p /\ p<=q<=3*p ->
 (3*value q d <= 5*p4 q)%Z -> (toll (p+q)<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 exists c, last -[tm]->* c /\ passed q p d B l y r c.
Proof.
 intros A H G (R & U & W).
 pose proof (upper q p d A H) as T.
 pose proof (price _ _ A) as P1. pose proof (dvSelect (p+q) _ y ltac:(lia) R ltac:(pose proof (four_pos 0);lia) T ltac:(lia) G) as D.
 pose proof (vendVC_ok _ _ _ D) as End. rewrite Nat2N.id in End.
 exact (pass_word _ _ _ _ _ _ r _ End W).
Qed.
End lin3e214_end.

Module lin3e214_five.
Import lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e213_pair.
Local Open Scope nat_scope.
Lemma train_sizes ka : 3<=ka ->
 10<=countT ka /\ countT ka<=sizeM ka<=3*countT ka.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 unfold countT,tsize,sizeM,PEof,PK. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque sizeM tsize PK.
End lin3e214_five.

Module lin3e215_cut.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e82_word lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge lin3e213_contact lin3e213_pair
 lin3e126_foldz lin3e214_end lin3e82_tok lin3e93_sweep lin3e213_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition boundary F U B l r :=
 let j:=stopAt F U in let h:=remGap F U in
 scene F j l (B-(cellsFN F j+h)) h r.
Definition Result F U B :=
 let j:=stopAt F U in let h:=remGap F U in
 let d:=deficit F U in
 cutoff F j h U /\
 mass F j (B-(cellsFN F j+h)) h=B /\
 (Z.of_N (usedFN F j j)-Z.of_nat h=d)%Z /\
 ((d<=0)%Z /\ j=0%N /\ Z.of_nat h=(-d)%Z \/
  (0<d)%Z /\ (1<=j)%N /\ h<=3 /\ (N.of_nat h<usedFN F j 1)%N).
Theorem to_boundary F U B s n g l r :
 famOK F -> (s<=maxSN F)%N -> offset F s g=U -> mass F s n g=B ->
 Result F U B /\ scene F s l n g r -[tm]->* boundary F U B l r.
Proof.
 intros K S1 E M.
 assert (T:(U<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) S1).
   unfold offset in E. lia. }
 destruct (exact_stop _ _ K T) as (C & D & H).
 split;[|exact (land _ _ _ _ _ _ _ l r B K C S1 E M)].
 unfold Result. cbv zeta. split;[exact C|].
 pose proof (cutoff_le F U _ _ s K C ltac:(unfold offset in E;lia)).
 destruct C as (A & O & J).
 split.
 - unfold mass in M |- *. unfold offset,psi in O,E. lia.
 - split;[exact D|]. unfold offset in O. unfold deficit.
   destruct H as [Z0|[I Y]].
   + rewrite Z0 in O |- *. left. lia.
   + right. pose proof (single_limit F _ K (conj I A)).
     destruct J as [J|J];[lia|].
     pose proof (lin3e194_cut.increasing F 0 (stopAt F U-1) K ltac:(lia) ltac:(lia)). lia.
Qed.
Definition familyO z := FO (S z) tE.
Definition posO z V y := (nextV z V y+bias [0%nat] (S z) tE)%Z.
Definition massO p B y := B+trainMass p+(10+y).
Lemma enough p q : 10<=p /\ p<=q<=3*p ->
 (toll (p+q)+Z.of_nat (12*S (p+q)) <=p4 p)%Z.
Proof.
 intros (A & B). pose proof (scale_square _ A).
 unfold toll,mdeZ. rewrite Nat2Z.inj_mul,!Nat2Z.inj_succ,!Nat2Z.inj_add.
 change (Z.of_nat 12) with 12%Z. nia.
Qed.
Definition stopO q p d B l y r :=
 boundary (familyO (p+q)) (posO (p+q) (trainOut q p d) y) (massO p B y) l r.
Definition testO q p d B y :=
 Result (familyO (p+q)) (posO (p+q) (trainOut q p d) y) (massO p B y).
Theorem dv_stop q p d B l y r last :
 10<=p /\ p<=q<=3*p ->
 (3*value q d <= 5*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 testO q p d B y /\ last -[tm]->* stopO q p d B l y r.
Proof.
 intros A H G Tl. pose proof (upper q p d A H) as T. destruct (price _ _ A) as (P & Q). pose proof (enough _ _ A) as D.
 set (k:=Z.to_nat (toll (p+q))). set (b:=y-k).
 assert (E:Z.of_nat k=toll (p+q)) by (unfold k,toll,mdeZ;lia). assert (Y0:k+b=y) by (unfold b;lia).
 replace (endpart y r) with (endpart k ([S0]^^b *> r)) in Tl by (unfold endpart;rewrite <-Y0,zsplit;reflexivity).
 destruct (cross_dv q p d B l k _ last A H ltac:(lia) Tl) as (c & X1 & W & J & m & (NE & LW & HH & EW) & C & ->).
 set (z:=p+q) in *. set (V:=trainOut q p d) in *.
 unfold Eh in EW. change (hv [0]) with 0%Z in EW. unfold nextV,dvValue in EW.
 assert (W1:data KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b)).
 { split;[exact NE|]. split;[exact HH|]. split;[exact LW|].
   split;[split;rewrite LW;lia|]. split.
   - unfold nextV,dvValue. lia.
   - unfold full,massO. lia. }
 destruct (discard KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b) l r
    ltac:(discriminate) W1) as (s & t & h & K & J1 & O & M1 & X2).
 destruct (to_boundary _ _ _ _ _ _ l r K J1 O M1) as (Z0 & X3).
 split;[exact Z0|]. unfold packet in X2. rewrite zsplit in X2.
 eapply evstep_trans;[exact X1|]. exact (evstep_trans _ _ _ _ X2 X3).
Qed.
End lin3e215_cut.

Module lin3e215_five.
Import lin3r_rules lin3e213_pair lin3e212_edge lin3e215_cut.
Local Open Scope nat_scope.
Definition stopped ka a v rho n l y r :=
 stopO (sizeM ka) (countT ka) (margin ka a v) (total ka a v rho n)
   (waiting ka a l) y r.
Definition landed ka a v rho n y :=
 testO (sizeM ka) (countT ka) (margin ka a v) (total ka a v rho n) y.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque sizeM.
End lin3e215_five.

Module lin3e220_boundary.
Import lin3e51_wake lin3r_rules lin3b1_jump lin3d25_train lin3r19_jump lin3e190_merge lin3e191_boundary lin3e194_cut lin3e213_contact lin3e215_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition debt q s g := (Z.of_N (usedFN (evenF q) s s)-Z.of_nat g)%Z.
Definition endAt q p d B l r :=
 point q d B l (trainR (dts p) r).
Definition PairBoundary q p d B l r c :=
 Result (evenF q) (threshold q d) B /\ c=endAt q p d B l r.
Theorem signed_contact q s n g p l r :
 (s<=maxSN (evenF q))%N ->
 let d:=debt q s g in let B:=mass (evenF q) s n g in
 let dst:=endAt q p d B l r in
 scene (evenF q) s l n g (trainR (dts p) r) -[tm]->* dst /\
 PairBoundary q p d B l r dst.
Proof.
 intros H d B dst.
 pose proof (used_psi _ _ s (or_introl eq_refl : famOK (evenF q)) H (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 assert (E:offset (evenF q) s g=threshold q d).
 { unfold threshold,d,debt,offset. lia. }
 destruct (to_boundary (evenF q) _ B _ n _ l (trainR (dts p) r)
    (or_introl eq_refl) H E eq_refl) as (Y & P).
 exact (conj P (conj Y eq_refl)).
Qed.
Theorem select_contact q p d B l r c :
 PairBoundary q p d B l r c ->
 let j:=atJ q d in let h:=atH q d in
 ((0<d)%Z <-> (1<=j)%N) /\ ((d<=0)%Z <-> j=0%N) /\
 (j=0%N -> Z.of_nat h=(-d)%Z) /\
 ((0<d)%Z -> ready q d B).
Proof.
 intros (A & _) j h. unfold Result in A. cbv zeta in A.
 replace (deficit (evenF q) (threshold q d)) with d in A
   by (unfold deficit,threshold;ring).
 destruct A as (C & M & D & T).
 change (due q j h=d) in D.
 change (mass (evenF q) j (counter q d B) h=B) in M.
 change (cutoff (evenF q) j h (threshold q d)) in C.
 destruct C as (J & _). change ((d<=0)%Z /\ j=0%N /\ Z.of_nat h=(-d)%Z \/ (0<d)%Z /\ (1<=j)%N /\ h<=3 /\ (N.of_nat h<usedFN (evenF q) j 1)%N) in T.
 destruct T as [T|T]; (split;[lia|];split;[lia|];split;[lia|];intro S1).
 - lia.
 - destruct T as (_ & P & U & V). exact (conj (conj (conj P J) (conj V D)) (conj U M)).
Qed.
End lin3e220_boundary.

Module lin3e220_branches.
Import lin3e51_wake lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3d25_train lin3c3_marker lin3r19_jump lin3e190_merge
 lin3e93_sweep lin3e213_train lin3e213_contact lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e203_ret lin3e213_pair lin3e212_edge
 lin3e212_place lin3e9_inv lin3e220_boundary lin3m2_ahalf lin3w_wipe.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition remain q d := Z.to_nat (-d) - cOv q.
Definition released q p d n l Xs r :=
 walkS l Xs (N.of_nat (5+n))
   (WOv q *> [S0]^^(remain q d) *> trainR (dts p) r).
Theorem full_pair q p d B l Xs r c :
 PairBoundary q p d B (ls l (btoks Xs)) r c ->
 (d+Z.of_nat (cOv q)<=0)%Z ->
 let n:=B-(cellsFN (evenF q) 0+Z.to_nat (-d)) in
 Z.of_nat (remain q d)=(-d-Z.of_nat (cOv q))%Z /\
 c -[tm]->+ released q p d n l Xs r.
Proof.
 intros H A n. destruct (select_contact _ _ _ _ _ _ _ H) as (_ & J & G & _).
 assert (I:atJ q d=0%N) by (apply J;lia).
 specialize (G I). assert (L:atH q d=Z.to_nat (-d)) by lia.
 split;[unfold remain;lia|].
 rewrite (proj2 H). unfold endAt,point,counter. rewrite I,L. fold n.
 pose proof (bc_ovf_x q 0 l (btoks Xs) n (remain q d) (trainR (dts p) r) (Lp_pos q)) as R.
 replace (usedF (FE q tE) 0 0+cOv q+remain q d) with (Z.to_nat (-d)) in R
   by (unfold usedF,remain;rewrite Nat.sub_diag;cbn [Nat.mul Nat.add];lia).
 unfold scene,evenF. change 0%N with (N.of_nat 0). rewrite phiFN_eq. cbn [phiF fst snd].
 unfold released,walkS. rewrite Nat2N.id. unfold CHr in R.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP in R. exact R.
Qed.
Lemma count_zero q s g n d :
 (s<=maxSN (evenF q))%N -> debt q s g=d -> (d<=0)%Z ->
 mass (evenF q) s n g-(cellsFN (evenF q) 0+Z.to_nat (-d))=3*N.to_nat s+n.
Proof.
 intros J D H. pose proof (used_psi (evenF q) s s (or_introl eq_refl) J (N.le_refl _)) as A.
 rewrite N.sub_diag in A. unfold psi in A. unfold mass,debt in *. lia.
Qed.
Theorem early_contact ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 let q:=sizeM ka in let p:=countT ka in let d:=margin ka a v in
 let B:=total ka a v rho n in let X:=waiting ka a l in
 exists last, merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> end_train p y r) rho n -[tm]->* last /\
 tailState q p d B X (endpart y r) last.
Proof.
 intros K H q p d B X. destruct (ranges ka K) as (E & T & Q).
 destruct H as (I & D & _ & G & M & A).
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (signed_contact q rho (N.to_nat n) (N.to_nat (avail ka a v)) p X (endpart y r) J) as R.
 cbv zeta in R.
 replace (debt q rho (N.to_nat (avail ka a v))) with d in R by
   (unfold d,margin,debt,q,sizeM,evenF,demand in *;lia).
 assert (L:(p4 q-3*p4 (S (countT ka))<d)%Z) by (unfold q,d,margin,countT,sizeM;rewrite <-p4_eq in M;lia).
 assert (D0:(0<d)%Z) by (unfold d,margin;lia).
 destruct R as (U & V).
 destruct (select_contact _ _ _ _ _ _ _ V) as (_ & _ & _ & Ready).
 destruct (run_markers q p d B X (endpart y r) T ltac:(unfold q,p;lia) (or_intror L) (Ready D0))
    as (last & P & W).
 exists last. split;[rewrite split_train by (unfold p;lia);eapply evstep_trans;[exact U|exact P]|exact W].
Qed.
End lin3e220_branches.

Module lin3e220_merge.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e35_kap lin3e36_res lin3e20_zone
 lin3e212_merge lin3e213_pair lin3e115_entry lin3e92_inv lin3e27_merge lin3e35_size lin3e28_free lin3e20_asc lin3e9_unit lin3e9_inv lin3e35_wok.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition billM ka i j := lin3e212_merge.debit (PK ka) (remT ka i j).
Definition gainM ka i j :=
 (128*4^Z.of_nat (PK ka)+1)*remT ka i j+OGc (S (PK ka)) (KR (PK ka)) true.
Definition paidM ka i j rho n :=
 (rho<LpN (sizeM ka))%N /\
 Z.of_N (demand (PK ka) rho)=billM ka i j /\
 3*Z.of_N rho+Z.of_N n+3=gainM ka i j.
Definition mergedM ka l Xs w r rho n :=
 scene (evenF (sizeM ka)) rho (ls l (btoks Xs)) (N.to_nat n) (w-4) r.
Definition wide_band ka i j :=
 12*Z.of_nat (PK ka)+16+4*remT ka i j<=6*4^Z.of_nat (PK ka).
(* the contact merge for any residue class c of the token: h digits that open the merge window, the bill in the wide band *)
Theorem merge_any ka i j h c l Xs w r s n :
 (3<=ka)%nat -> (2<=j)%nat -> remT ka i j mod mZ h=c -> lin3e28_merge.mwin true (PK ka) (ka+4) h (Z.to_N ((12*Z.of_nat (PK ka)+16+4*c) mod 4^Z.of_nat (S
   (S h))))=true -> wide_band ka i j ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros K J V Win A W P t T Hs U Hb. unfold wide_band in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED. fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A T. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=6*4^Z.of_nat P) by (rewrite ED;(clear - A T;lia)).
 destruct (mergeB_trail true P (ka+4) h s n (KR P) t c Hs Hb U S1 S3 V ltac:(rewrite ED;exact Win)) as (q & rho & m & EM & EP & OG & PE).
 replace q with (PEof P) in EM,PE by (rewrite EP;unfold PEof;lia).
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r EM ltac:(clear - W;lia))
   as (_ & I & Run).
 exists rho,m. split.
 - split;[exact I|]. split;[|exact OG].
   unfold demand,billM,lin3e212_merge.debit. fold P t.
   rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
     ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
   rewrite N.sub_diag,PE. reflexivity.
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by (clear;lia). exact Run.
Qed.
Lemma band_wide ka i j : bandR ka i j=true -> wide_band ka i j.
Proof.
 unfold bandR,wide_band. intros A. apply Z.leb_le in A.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PK ka)) ltac:(clear;lia)). lia.
Qed.
Theorem wide_merge ka i j l Xs w r s n :
 (3<=ka)%nat -> (2<=j)%nat -> valOKh ka i j -> wide_band ka i j ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof. intros K J V. exact (merge_any ka i j (hK ka) (clK ka) l Xs w r s n K J (remT_resH ka K i j J V) (lin3e493_word.mwin_K ka K)). Qed.
Theorem regular_merge ka i j l Xs w r s n :
 (3<=ka)%nat -> (2<=j)%nat -> valOKh ka i j -> bandR ka i j=true ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros K J V B. exact (wide_merge _ _ _ _ _ _ _ _ _ K J V (band_wide _ _ _ B)).
Qed.
End lin3e220_merge.

Module lin3e220_choice.
Import lin3e51_wake lin3r_rules lin3r_round lin3b1_jump lin3d25_train lin3e190_merge lin3e213_contact lin3e212_merge lin3e213_pair lin3e9_inv
 lin3e220_boundary lin3e220_merge lin3e220_branches lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition signedM ka i j w := (billM ka i j+4-Z.of_nat w)%Z.
Definition massM ka rho m w :=
 mass (evenF (sizeM ka)) rho (N.to_nat m) (w-4).
Definition countM ka i j := Z.to_nat (gainM ka i j-3).
Definition residueM ka i j w := remain (sizeM ka) (signedM ka i j w).
Theorem choose_merge ka i j rho m w l Xs p r :
 paidM ka i j rho m -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in let B:=massM ka rho m w in
 let X:=ls l (btoks Xs) in let c:=endAt q p d B X r in
 mergedM ka l Xs w (trainR (dts p) r) rho m -[tm]->* c /\
 PairBoundary q p d B X r c /\
 ((Z.of_nat w<billM ka i j+4)%Z <-> (1<=atJ q d)%N) /\
 ((billM ka i j+4<=Z.of_nat w)%Z <-> atJ q d=0%N) /\
 ((d+Z.of_nat (cOv q)<=0)%Z ->
    Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv q))%Z /\
    c -[tm]->+ released q p d (countM ka i j) l Xs r).
Proof.
 intros (I & D & G) W q d B X c.
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 assert (E:debt q rho (w-4)=d).
 { unfold debt,d,signedM,q,evenF,sizeM,demand in *. lia. }
 pose proof (signed_contact q rho (N.to_nat m) (w-4) p X r J) as P.
 cbv zeta in P. rewrite E in P. fold B in P. destruct P as (U & H).
 split;[exact U|]. split;[exact H|].
 destruct (select_contact _ _ _ _ _ _ _ H) as (A & A0 & _).
 split;[unfold d,signedM in *;lia|]. split;[unfold d,signedM in *;lia|].
 intro Z0. pose proof (full_pair q p d B l Xs r c H Z0) as V.
 cbv zeta in V. replace (B-(cellsFN (evenF q) 0+Z.to_nat (-d))) with (countM ka i j) in V.
 - exact V.
 - unfold B,massM. fold q. rewrite (count_zero _ _ _ _ _ J E ltac:(lia)).
   unfold countM. lia.
Qed.
End lin3e220_choice.

Module lin3e221_blocks.
Import lin3e36_resK lin3e115_entry lin3e89_tokj lin3e92_crossz lin3e83_law lin3e115_e2.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition values ka i t := tok1 ka i :: map (tokJ ka i) (seq 2 t).
Definition blocks ka i t := rev (map Z.to_N (values ka i t)).
Definition enables ka i t :=
 valOK ka i (2+t) /\ (capK ka <= tokJ ka i (2+t))%Z.
Definition token_floor ka i t :=
 (6<=tok1 ka i)%Z /\ forall j, 2<=j<=1+t -> (capK ka<=tokJ ka i j)%Z.
Lemma more_block ka i t :
 blocks ka i (S t)=Z.to_N (tokJ ka i (2+t))::blocks ka i t.
Proof.
 unfold blocks. replace (values ka i (S t)) with (values ka i t++[tokJ ka i (2+t)]) by (unfold values; rewrite seq_S,map_app; reflexivity).
 rewrite map_app,rev_app_distr. cbn [map rev app]. reflexivity.
Qed.
Lemma generated_blocks ka i t Bs y :
 map Z.of_N (rev Bs)++[Z.of_N y]=values ka i t ->
 y::Bs=blocks ka i t.
Proof.
 intro D. unfold blocks. rewrite <-D,map_app,map_map.
 replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs).
 - rewrite rev_app_distr,rev_involutive. cbn [rev map app]. rewrite N2Z.id. reflexivity.
 - symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Lemma decode_blocks ka i t : 3<=ka -> token_floor ka i t ->
 let X:=Z.to_N (tok1 ka i) in
 let Xs:=map Z.to_N (map (tokJ ka i) (seq 2 t)) in
 Forall (fun x=>(2<=x)%N) (X::Xs) /\ Z.of_N X=tok1 ka i /\
 map Z.of_N Xs=map (tokJ ka i) (seq 2 t).
Proof.
 intros K (A & T) X Xs. pose proof (capK_big ka K) as LB.
 assert (L:forall z, In z (map (tokJ ka i) (seq 2 t)) -> (4098<=z)%Z).
 { intros z H. apply in_map_iff in H as (j & <- & I). apply in_seq in I.
   specialize (T j ltac:(lia)). lia. }
 split.
 - constructor;[unfold X;lia|]. apply Forall_forall. intros x H.
   apply in_map_iff in H as (z & <- & H). specialize (L _ H). lia.
 - split;[unfold X;lia|]. unfold Xs. rewrite map_map.
   rewrite <- (map_id (map (tokJ ka i) (seq 2 t))) at 2.
   apply map_ext_in. intros x H. specialize (L _ H). lia.
Qed.
Lemma enable_down ka i t j :
 3<=ka -> enables ka i t -> 2<=j<=2+t ->
 valOK ka i j /\ (capK ka<=tokJ ka i j)%Z.
Proof.
 intros K (V & C) H.
 pose proof (valOK_i ka K i (2+t) ltac:(lia) V).
 pose proof (tokJ_anti ka i j (2+t) ltac:(lia) ltac:(lia) ltac:(lia)).
 split;[unfold valOK in *;lia|lia].
Qed.
Lemma floor_out ka nn b t : 3<=ka -> fitsK ka nn -> b+4<=nn ->
 enables ka (i6K ka b) t -> token_floor ka (i6K ka b) (S t).
Proof.
 intros K F J V. split.
 - pose proof (tok1_ge ka nn K F (b+2) ltac:(lia)). unfold i6K. lia.
 - intros j H. apply (proj2 (enable_down _ _ _ j K V ltac:(lia))).
Qed.
End lin3e221_blocks.

Module lin3e220_front.
Import lin3e36_resK lin3e115_entry lin3e89_pop lin3e92_crossz lin3e83_law lin3e92_inv lin3e89_climb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_gap ka nn b :
 (3<=ka)%nat -> fitsK ka nn -> (b+4<=nn)%nat ->
 let i:=i6K ka b in
 valOK ka i 2 -> capK ka<=tokJ ka i 2 ->
 exists g, tok1 ka (i4K ka b)-2=Z.of_nat g+roomK ka (b+2) /\
  15*remT ka i 2=15*Z.of_nat g-bA15 ka (b+2).
Proof.
 intros K F J i V C.
 pose proof (tok2_first ka nn K F b J) as X. fold (i6K ka b) in X. fold i in X.
 pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold expOK,valOK in *;lia)) as T.
 destruct (arr_vals ka nn (b+2) K F ltac:(lia)) as (s & n & _ & _ & _ & A & _).
 destruct (land_reg ka K i 2 (le_n 2) V C (remT ka i 2) ltac:(lia)) as (Y & _).
 exists (Z.to_nat (tok1 ka (i4K ka b)-2-roomK ka (b+2))).
 unfold i4K. lia.
Qed.
End lin3e220_front.

Module lin3e221_cross.
Import lin3r_rules lin3r_round lin3b1_jump lin3e13_turn lin3e35_kap lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e92_crossz
 lin3e83_law lin3s3_ret lin3e92_inv lin3e92_climb lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_front lin3e221_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem cross_hidden ka nn b t l r (G:N) Ke W0 r0 :
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0 = [S0]^^(N.to_nat G) *> r ->
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t -> (4096<=G)%N ->
 let P:=PK ka in let i:=i6K ka b in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 lin3w_wipe.CHr (two_more ka b l) (Ke ++ btoks (blocks ka (i4K ka b) t)) W0 r0 -[tm]->+
 Arr l (blocks ka i t) P s n (G-4) r.
Proof.
 intros HK HW R K F J A M HG P i z s n. fold i in M.
 destruct (enable_down _ _ _ 2 K M ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D). fold i in D.
 set (X:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X Xs in L,EX,EY.
 destruct (climb_tokJ_reg ka nn b l Ke W0 r0 X Xs t g (remT ka i 2)
    K F J HK HW L EX EY ltac:(rewrite EX;exact H) D
    ltac:(intro Z0;exact (enable_down ka i t (t+1) K M ltac:(lia))))
   as (_ & Bs & sf & nf & Ge & Y & S1 & U & Run).
 fold (i6K ka b) in Y,U,Run. fold i in Y,U,Run.
 fold P in U,Run,S1.
 pose proof (generated_blocks ka i t Bs _ Y) as B.
 destruct M as (W & C3).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as T.
 fold z P in T.
 destruct (land_reg ka K i (2+t) ltac:(lia) W C3 z ltac:(fold P;lia)) as (T0 & Land).
 assert (N1:(Ge-bOf (S P) sf)%N=Z.to_N z) by (clear - U T T0;lia).
 rewrite <-N1 in Land.
 assert (HP:1<=P) by (unfold P,PK;lia).
 destruct (lin3e15_inst.e9_unit P HP sf nf Ge G (ls l (btoks Bs)) r S1
    ltac:(clear - U T T0;lia) Land HG) as (S2 & _ & D2 & Q & Run2).
 rewrite N1 in S2,D2,Q,Run2. rewrite Z2N.id in D2,Q by (clear - T0;lia).
 fold s n in S2,D2,Q,Run2. rewrite <- (KR_KU _ HP) in D2.
 split;[exact T0|]. split;[exact S2|]. split;[clear - D2;lia|]. split;[exact Q|].
 rewrite R in Run.
 eapply progress_evstep_trans;[exact Run|].
 unfold Arr. rewrite <-B. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (6+3*sf+nf)) with (6+3*N.to_nat sf+N.to_nat nf)
    by (clear;lia). exact Run2.
Qed.
Theorem cross_all ka nn b t l r (G:N) :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t -> (4096<=G)%N ->
 let P:=PK ka in let i:=i6K ka b in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 walkS (two_more ka b l) (blocks ka (i4K ka b) t) (G+2) r -[tm]->+
 Arr l (blocks ka i t) P s n (G-4) r.
Proof.
 intros K F J A M HG P i z s n.
 destruct (cross_hidden ka nn b t l r G [] (repeat Tp (S (N.to_nat G))) r (Forall_nil _) eq_refl (rs_tl0_rep _ _) K F J A M HG) as (H1 & H2 & H3 & H4 & H5).
 split;[exact H1|]. split;[exact H2|]. split;[exact H3|]. split;[exact H4|].
 rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)). exact H5.
Qed.
End lin3e221_cross.

Module lin3e690_price.
(* The affine size step P -> 4P+8 becomes multiplication by four
   in the coordinate 3P+8. This holds from the initial row onward. *)
Import lin3e20_zone lin3e35_kap lin3e38_lvl.
Local Open Scope nat_scope.
Lemma pl_balance k i : 3*PL k i+8=4^i*(3*PK k+8).
Proof.
 induction i as [|i IH].
 - cbn [PL Nat.pow]. lia.
 - change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx.
   rewrite Nat.pow_succ_r', <-Nat.mul_assoc. lia.
Qed.
Lemma pl_bounds k i :
 4^i*PK k<=PL k i /\ PL k i+3<=4^i*(PK k+3).
Proof.
 pose proof (pl_balance k i) as E.
 pose proof (Nat.pow_nonzero 4 i ltac:(lia)).
 rewrite Nat.mul_add_distr_l in E|-*. nia.
Qed.
End lin3e690_price.
