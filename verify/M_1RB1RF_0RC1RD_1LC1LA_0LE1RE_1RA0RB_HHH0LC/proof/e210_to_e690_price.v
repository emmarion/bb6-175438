(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi
 e115_to_e211_gate e126_to_e133_vlife e126_to_e402_gate e12_to_e12_place e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl
 e21_to_e196_balance e27_to_e38_up e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e485_to_e493_digits e50_to_e54_e3end e50_to_e87_run
 e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e212_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e212_short.
Import lin3e16_res lin3e35_kap lin3e78_old lin3s7_blk lin3e115_entry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma next_scale ka : (1<=ka)%nat -> P0K (S ka) = (4*P0K ka+11)%nat.
Proof.
 intro K. unfold P0K,lK. replace (S ka-1)%nat with (S (ka-1)) by lia.
 rewrite LpN_S. lia.
Qed.
End lin3e212_short.

Module lin3e212_edge.
Import lin3e26_step lin3e92_inv lin3r_rules lin3t_round lin3b1_jump lin3e212_short lin3e212_merge lin3e35_kap lin3e20_zone lin3e115_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
 lin3r19_jump lin3e9_unit lin3e190_merge lin3r_round lin3e136_gap lin3e136_frz lin3e35_kap lin3e35_cst lin3m2_ahalf lin3w_wipe.
Local Open Scope nat_scope.
Definition evenF q := FE q tE.
Definition base q := (psi (evenF q) 0 - bias q)%Z.
Definition value q d := (d + base q)%Z.
Definition debt q j h := (Z.of_N (usedFN (evenF q) j j) - Z.of_nat h)%Z.
Lemma base_range q : (-5*Z.of_nat q <= base q <= -2*Z.of_nat q)%Z.
Proof.
 pose proof (cells_fam (FE q tE) 0 (or_introl eq_refl) (N.le_0_l _)) as H.
 change (N.of_nat (cellsFN (FE q tE) 0) =
     baseF (FE q tE) + 0 + cellsW (blkN q 0))%N in H.
 pose proof (cellsW_le (blkN q 0)) as L. rewrite blkN_length in L.
 cbn [baseF tlen tc length] in H. unfold base,evenF,psi,bias. lia.
Qed.
(* Keep the whole register, including its actual gap, when handing
   it to the next word. Neither the word nor the next step needs a
   canonical representative for that gap. *)
Definition holding s B l r c :=
 exists W G n, Rep s W G /\ n+clS s W+N.to_nat G=B /\
 c=cfgS s W l n ([S0]^^(N.to_nat G) *> r).
(* Once the gap reaches the last word, the final price is its cell
   count. In the contact coordinates that price is cOv minus base. *)
Lemma last_gap q I : 1<=q ->
 gfrz q I=(base q-I-Z.of_nat (cOv q))%Z.
Proof.
 intro Q. assert (C:cwx q=Z.of_N (kapG 1 q)).
 { unfold cwx,kapG. rewrite <-blkN_eq. replace (N.of_nat (Lp q-1)) with (LpN q-1)%N by
     (rewrite LpN_eq;lia). reflexivity. }
 unfold gfrz,base,evenF,bias. rewrite C.
 destruct q as [|p];[lia|]. rewrite psiE_gen. pose proof (cOv_gen p).
 cbn [baseF tlen tc length]. lia.
Qed.
Lemma empty_return q I W G g :
 2<=q -> Rep (KE,[],q,I) W G -> (12*Z.of_nat q<=I+Z.of_N G)%Z ->
 (I+Z.of_nat (cOv q)<=Z.of_nat g+base q)%Z ->
 forall l K n r, exists a,
 (Z.of_nat a=Z.of_nat (n+cl KE [] W+N.to_nat G)+I+bias q)%Z /\
 cfgK KE [] W (ls l K) n ([S0]^^(N.to_nat G) *> [S0]^^g *> r) -[tm]->+
 CHr l K (repeat Tp (S (3+a)))
   (WOv q *> [S0]^^(Z.to_nat (Z.of_nat g+base q-I-Z.of_nat (cOv q))) *> r).
Proof.
 intros Q (U & L & H & E) Pay Room l K n r.
 assert (R:Rep (KE,[],q,I-Z.of_nat g)%Z W (G+N.of_nat g)%N).
 { split;[exact U|]. split;[exact L|]. split;[exact H|lia]. }
 assert (Price:gfrz q (I-Z.of_nat g)=(Z.of_nat g+base q-I-Z.of_nat (cOv q))%Z)
   by (rewrite last_gap by lia;lia).
 destruct (freeze KE _ _ _ _ Q R ltac:(lia) ltac:(rewrite Price;lia) l K n r) as (X & Run & Cost).
 rewrite Price,N2Nat.inj_add,Nat2N.id,zeros_add in Run. cbn [freeze_tape isV kT tc] in Run.
 rewrite <-lin3e58_eb.wov_fzB in Run by lia. replace (S (q-1)) with q in Run by lia.
 cbn [tofs] in Cost. exists (X-4). split.
 - unfold bias. lia.
 - unfold WOv. rewrite Str_app_assoc,<-rs_flat.
   replace (S (3+(X-4))) with X by lia. exact Run.
Qed.
Lemma pass_word s word len s' B l r c :
 StepOKC s word len s' -> holding s B l (word r) c ->
 exists dst, c -[tm]->* dst /\ holding s' (B+len) l r dst.
Proof.
 intros Run (W & G & n & R & <- & ->).
 destruct (Run W G R l n r) as (X & T & m & A & P & E).
 eexists. split;[exact P|]. exists X,T,m. exact (conj A (conj E eq_refl)).
Qed.
(* Any block is already a register. Its current gap contributes to
   the mass and subtracts the same amount from the reading. *)
Lemma scene_holds q j n h l r :
 1<=q -> (j<LpN q)%N ->
 holding (KE,[],q,value q (debt q j h)) (mass (evenF q) j n h) l r
   (scene (evenF q) j l n h r).
Proof.
 intros Q B.
 assert (T:(j<=maxSN (evenF q))%N) by (change (j<=LpN q-1)%N;lia).
 pose proof (used_psi (evenF q) j j (or_introl eq_refl) T (N.le_refl _)) as A.
 rewrite N.sub_diag in A.
 pose proof (psi_fam_G (FE q tE) j (or_introl eq_refl) T B) as P.
 unfold offF in P. cbn [levF rrF hdF isOdd baseF tlen tc length] in P.
 exists (blkN q j),(N.of_nat h),n. split.
 - pose proof (blkN_length q j) as L.
   split;[intro E;rewrite E in L;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold Eh,value,base,debt,bias. rewrite Ew_Ev in P. change (hv []) with 0%Z. unfold evenF in *. lia.
 - unfold mass,cellsFN,scene,evenF. rewrite Nat2N.id. cbn [phiFN].
   rewrite <-lin3d31_orbit.phiE_N. unfold phiE. rewrite <-blkN_eq,N2Nat.id. split;reflexivity.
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
Definition massO p B y := B+trainMass p+(10+y).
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
Lemma run_markers q p d B l s c :
 5<=p -> p+3<=q<=3*p ->
 (p4 q<=2*d)%Z ->
 holding (KE,[],q,value q d) B l (trainR (dts p) s) c ->
 exists last,c -[tm]->* last /\
    tailState q p d B l s last.
Proof.
 intros P Q L R.
 assert (Scale:(p4 (S (S (S p)))<=p4 q)%Z)
   by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 rewrite !fourS in Scale. pose proof (base_range q).
 pose proof (lin3e38_lvk.p4_lin p P) as T. rewrite <-p4_eq in T.
 pose proof (gapZ (p-1)) as Y. replace (S (p-1)) with p in Y by lia.
 refine (through_KE [] q p (value q d) B l s _ _ _ R).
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
Theorem cross_dv q p d B l y r last :
 10<=p /\ p<=q<=3*p ->
 (3*value q d <= 5*p4 q)%Z -> (toll (p+q)<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 exists c, last -[tm]->* c /\
 holding (KE,[0],S (p+q),nextV (p+q) (trainOut q p d) y) (massO p B y) l r c.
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

Module lin3e220_branches.
Import lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition remain q d := Z.to_nat (-d) - cOv q.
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
(* The token, debt and remaining gap determine the same register
   at every level, including the first two contacts. *)
Definition mergedMass P r h :=
 Z.to_nat (r+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat h).
Lemma demand_exact P r rho :
 (rho<LpN (PEof P))%N ->
 psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*r+PEc (S P) (KR P) true ->
 Z.of_N (demand P rho)=lin3e212_merge.debit P r.
Proof.
 intros I D. unfold demand,lin3e212_merge.debit.
 rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN (PEof P)-1)%N;lia) (N.le_refl _)).
 rewrite N.sub_diag,D. reflexivity.
Qed.
Import lin3e93_sweep.
Lemma paid_register P r rho m h l s :
 (4<=h)%nat -> (rho<LpN (PEof P))%N ->
 Z.of_N (demand P rho)=lin3e212_merge.debit P r ->
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true ->
 let q:=PEof P in let d:=lin3e212_merge.debit P r+4-Z.of_nat h in
 holding (KE,[],q,value q d) (mergedMass P r h) l s
   (scene (evenF q) rho l (N.to_nat m) (h-4) s).
Proof.
 intros H I D O q d.
 pose proof (scene_holds q rho (N.to_nat m) (h-4) l s ltac:(unfold q,PEof;lia) I) as A.
 replace (debt q rho (h-4)) with d in A by (unfold d,debt,q,evenF;unfold demand in D;lia).
 replace (mergedMass P r h) with (mass (evenF q) rho (N.to_nat m) (h-4));[exact A|].
 pose proof (used_psi (evenF q) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN q-1)%N;unfold q;lia) (N.le_refl _)) as E.
 rewrite N.sub_diag in E. unfold demand,lin3e212_merge.debit in D.
 replace ((128*4^Z.of_nat P+1)*r) with (128*4^Z.of_nat P*r+r) in O by ring.
 unfold mass,mergedMass,evenF,q. unfold evenF,q in E. unfold psi in E,D. lia.
Qed.
Import lin3e104_cst lin3e38_sz lin3e39_sz.
Lemma contact_range P r h :
 SzOK P -> 0<=r -> 4*r<=4^Z.of_nat P -> (4<=h)%nat -> 2*Z.of_nat h<=p4 (PEof P) ->
 let d:=lin3e212_merge.debit P r+4-Z.of_nat h in
 p4 (PEof P)<=2*d /\ 2*d<3*p4 (PEof P).
Proof.
 intros R L U H B d.
 pose proof (lin3e212_cost.merge_floor P R r L).
 pose proof (lin3e214_ceiling.ceiling P R r ltac:(pose proof (proj1 (proj1 R));lia) U).
 unfold d,lin3e212_merge.debit. rewrite p4_eq in B |- *. lia.
Qed.
Lemma merged_bound P r h :
 RegSz P -> 0<=r -> 4*r<=4^Z.of_nat P -> Z.of_nat h<=120*p4 (PEof P) ->
 Z.of_nat (mergedMass P r h)<=256*p4 (PEof P).
Proof.
 intros R L U H.
 pose proof (L_A P R). pose proof (n_A P R). pose proof (OGPE_R P R).
 assert (B:4^Z.of_nat P<=p4 (PEof P)) by (rewrite p4_eq;apply Z.pow_le_mono_r;unfold PEof;lia).
 unfold mergedMass. lia.
Qed.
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
   exact (demand_exact P t rho I PE).
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by (clear;lia). exact Run.
Qed.
Lemma band_wide ka i j : bandR ka i j=true -> wide_band ka i j.
Proof.
 unfold bandR,wide_band. intros A. apply Z.leb_le in A.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PK ka)) ltac:(clear;lia)). lia.
Qed.
End lin3e220_merge.

Module lin3e220_choice.
Import lin3t_round lin3k_phi lin3e51_wake lin3r_rules lin3r_round lin3b1_jump lin3d25_train lin3e190_merge lin3e213_contact lin3e212_merge lin3e213_pair lin3e9_inv
 lin3e220_merge lin3e220_branches lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition signedM ka i j w := (billM ka i j+4-Z.of_nat w)%Z.
Definition countM ka i j := Z.to_nat (gainM ka i j-3).
Definition residueM ka i j w := remain (sizeM ka) (signedM ka i j w).
(* The merge gives both the remaining demand and three times the
   current index plus the counter. Overflow uses exactly these two
   quantities, so its walk can start at the merge's actual index. *)
Theorem overflow_merge ka i j rho m w l Xs r :
 paidM ka i j rho m -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in
 (d+Z.of_nat (cOv q)<=0)%Z ->
 mergedM ka l Xs w r rho m -[tm]->+
 walkS l Xs (N.of_nat (5+countM ka i j))
   (WOv q *> [S0]^^(residueM ka i j w) *> r).
Proof.
 intros (I & D & G) W q d O.
 assert (L:N.to_nat rho<Lp q) by (unfold q;rewrite LpN_eq in I;lia).
 pose proof (bc_ovf_x q (N.to_nat rho) l (btoks Xs) (N.to_nat m) (residueM ka i j w) r L) as Run.
 pose proof (usedFN_eq (FE q tE) (N.to_nat rho) (N.to_nat rho)) as Cost. rewrite N2Nat.id in Cost.
 change (Z.of_N (usedFN (FE q tE) rho rho)=billM ka i j) in D.
 replace (usedF (FE q tE) (N.to_nat rho) (N.to_nat rho)+cOv q+residueM ka i j w)
  with (w-4) in Run by (unfold residueM,remain;fold d q;unfold d,signedM in *;lia).
 pose proof (phiFN_eq (FE q tE) (N.to_nat rho)) as F. rewrite N2Nat.id in F.
 unfold mergedM,scene,evenF. fold q. rewrite F. cbn [phiF fst snd].
 replace (countM ka i j) with (3*N.to_nat rho+N.to_nat m) by (unfold countM;lia).
 rewrite (walkS_chr _ _ _ _ (3+(3*N.to_nat rho+N.to_nat m))) by (rewrite Nat2N.id;lia).
 exact Run.
Qed.
End lin3e220_choice.

Module lin3e221_blocks.
Import lin3e36_resK lin3e115_entry lin3e89_tokj lin3e92_crossz lin3e83_law lin3e115_e2 lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition values ka i t := tok1 ka i :: map (tokJ ka i) (seq 2 t).
Definition blocks ka i t := rev (map Z.to_N (values ka i t)).
Definition enables ka i t :=
 valOK ka i (2+t) /\ (capK ka <= tokJ ka i (2+t))%Z.
Lemma more_block ka i t :
 blocks ka i (S t)=Z.to_N (tokJ ka i (2+t))::blocks ka i t.
Proof.
 unfold blocks. replace (values ka i (S t)) with (values ka i t++[tokJ ka i (2+t)]) by (unfold values; rewrite seq_S,map_app; reflexivity).
 rewrite map_app,rev_app_distr. cbn [map rev app]. reflexivity.
Qed.
(* The upper estimate does not require a lower token threshold.
   In particular, the gap arithmetic itself is independent of the gates. *)
Lemma rem_nonneg ka i j : 3<=ka -> 2<=j -> expOK i j -> (0<=remT ka i j)%Z.
Proof.
 intros K J E. pose proof (tok_ub ka K i j J E) as B.
 rewrite <- (KRv_eq ka K) in B. pose proof (tok_div3 ka K i j J E). lia.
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
End lin3e221_blocks.

Module lin3e484_pre.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3c3_marker lin3e92_inv lin3e83_law lin3e36_resK lin3e89_climb
 lin3e89_pop lin3e89_e83 lin3e89_tokj lin3e9_unit lin3s3_fdesc lin3e205_turn lin3b1_jump lin3e89_arr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition child_gap ka i g l r :=
 cfgR (ls l [2;Z.to_nat (tok1 ka i)]) 2
  (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2)))
  (tc t1 *> [S0]^^g *> mk6 *> r).
Definition before_child ka i := child_gap ka i (Z.to_nat (remT ka i 2)).
(* A pair has the same fee for a fresh input and a returning token. *)
Definition paid_gap ka i v g :=
 (15*Z.of_nat g=15*(Z.of_nat v-2-room_at ka i)-fee15 ka i)%Z.
Lemma pay_first ka i : 3<=ka -> (2<=tok1 ka i)%Z ->
 paid_gap ka (i+2) (Z.to_nat (tok1 ka i)) (Z.to_nat (remT ka (i+2) 2)).
Proof.
 intros K T.
 pose proof (lin3e221_blocks.rem_nonneg ka (i+2) 2 K ltac:(lia) ltac:(unfold expOK;lia)).
 pose proof (tok_div3 ka K (i+2) 2 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 pose proof (tok2_alg ka i K). rewrite (KR_val ka K) in D. unfold paid_gap. lia.
Qed.
Lemma aligned_wipe ka a nn v g l r :
 3<=ka -> fitsK ka nn -> a+2<=nn -> paid_gap ka (i0K ka+a) v g ->
 wipe_to ka (i0K ka+a) v l r (child_gap ka (i0K ka+a) g l r).
Proof.
 intros H F A Pay.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 change (15*Z.of_nat g=15*(Z.of_nat v-2-roomK ka a)-bA15 ka a)%Z in Pay.
 set (b:=bOf (S (PK ka)) s).
 set (z:=N.to_nat b+g).
 assert (G:(Z.of_nat (v-2)=Z.of_nat z+roomK ka a)%Z).
 { assert (R:(0<=roomK ka a)%Z) by (unfold roomK,gZ,pZ;lia).
   unfold z,b. lia. }
 intros Ktop W0 r0 HK HW HR.
 pose proof (pop_arr ka nn a l Ktop W0 r0 (v-2) z (mk6 *> r) H F A
   HK HW HR G) as Path.
 rewrite Es,En in Path.
 replace (2*P0K ka+3) with (S (PK ka)) in Path by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Path by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) in Path by lia.
 pose proof (flevel_bOf (S (PK ka)) s (N.of_nat z) ltac:(unfold PK;lia)
    ltac:(unfold z,b;lia)) as Step.
 pose proof (proj2 (flevel_spec (S (PK ka)) t1 s (N.of_nat z) b l (N.to_nat n) (mk6 *> r)
   (or_intror eq_refl) ltac:(unfold PK;lia) W Step)) as Run.
 replace (S (PK ka)-1) with (PK ka) in Run by lia.
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold child_gap. rewrite <-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat z-b)) with g in Run by (unfold z;lia).
 exact Run.
Qed.
End lin3e484_pre.

Module lin3e486_front.
Import List lin3r_rules lin3e16_res lin3e78_old lin3r_round lin3w_episodes lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e484_pre
 lin3e13_turn lin3e212_merge lin3e221_blocks lin3e205_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition two_in ka i l :=
 resN l [lin3e78_old.chk ka (i+2);lin3e78_old.chk ka (S (i+2))].
(* Exposing one token appends a gap and a six-cell marker.
   Neither the prefix Ke nor the pending word needs a normal form. *)
Lemma push_gap Ke x W r :
 rs (tl0 (fw (Ke++[2;N.to_nat x]) W)) r =
 [S0]^^(N.to_nat (x-2)) *> mk6 *> rs (tl0 (fw Ke W)) r.
Proof.
 rewrite lin3d0_closure.fw_app,lin3s3_ret.returned_fw,N2Nat.inj_sub. reflexivity.
Qed.
End lin3e486_front.

Module lin3e448_cross.
Import lin3e9_inv lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e221_blocks lin3e20_asc lin3e9_unit lin3e212_merge lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition arrival ka i t l G r :=
 let P:=PK ka in let z:=Z.to_N (remT ka i (2+t)) in
 Arr l (blocks ka i t) P (exS P z) (exN P z) (G-4) r.
Definition before_merge ka i t w l r :=
 let P:=PK ka in let z:=Z.to_N (remT ka i (2+t)) in
 Arr l (blocks ka i t) P (exS P z) (exN P z) (6*LpN P-4) (trainS P (N.of_nat w) r).
Definition arrival_data ka i t :=
 let P:=PK ka in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z.
End lin3e448_cross.

Module lin3e494_follow.
Import lin3r_rules lin3r_round lin3e35_kap lin3b1_jump lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_inv lin3e484_pre lin3e9_unit
 lin3e20_asc lin3s3_ret lin3e486_front lin3e221_blocks lin3e92_crossz lin3e448_cross lin3e205_turn lin3w_episodes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma next_gap ka i j : 3<=ka -> 2<=j -> 2*(S j)<=i+2 ->
 (tokJ ka (i+2) (S j)<tokJ ka i j)%Z /\
 (remT ka (i+2) (S j)=tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))%Z.
Proof.
 intros K J I.
 pose proof (tok_div3 ka K (i+2) j J ltac:(unfold expOK;lia)).
 pose proof (tok_div3 ka K (i+2) (S j) ltac:(lia) ltac:(unfold expOK;lia)).
 pose proof (tokJ_row ka (i+2) j J ltac:(lia)) as T.
 replace (i+2-2) with i in T by lia. lia.
Qed.
(* Each token adds one landing. The price recurrence supplies the
   following gap independently of the argument used for the landing. *)
Definition landings ka i t := forall j, 2<=j<=2+t ->
 (capK ka<=tokJ ka i j)%Z /\ (0<=remT ka i j)%Z /\ LandP (PK ka) (Z.to_N (remT ka i j)).
Theorem follow_blocks ka i t l G r Ke W0 r0 :
 3<=ka -> 2*(2+t)<=i+2 -> (2<=tok1 ka i)%Z -> landings ka (i+2) t -> (4096<=G)%N ->
 (forall v, wipe_to ka (i+2) (Z.to_nat (tok1 ka i)) l v (before_child ka (i+2) l v)) ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (fw Ke W0)) r0=[S0]^^(N.to_nat G) *> r ->
 arrival_data ka (i+2) t /\
 lin3w_wipe.CHr (two_in ka i l) (Ke++btoks (blocks ka i t)) W0 r0 -[tm]->+
 arrival ka (i+2) t l G r.
Proof.
 revert G r Ke. induction t as [|t IH];intros G r Ke K I Start All H W HK HW Rear;
 unfold arrival_data,arrival;cbv zeta;
 set (a:=i+2);set (P:=PK ka);set (z:=remT ka a (2+_));
 set (s:=exS P (Z.to_N z));set (n:=exN P (Z.to_N z));
 assert (HP:1<=P) by (unfold P,PK;lia).
 - change (2+0) with 2 in (value of z).
   destruct (All 2 ltac:(lia)) as (_ & Z & D). fold a in Z,D. fold z P in Z,D.
   destruct (lin3e15_inst.e9_child P HP _ D) as (B & _ & U & V & Run).
   rewrite Z2N.id in U,V by exact Z. rewrite <-(KR_KU _ HP) in U. fold s n in B,U,V,Run.
   refine (conj (conj Z (conj B (conj _ V))) _);[lia|].
   specialize (Run (ls l [2;Z.to_nat (tok1 ka a)]) G r H).
   replace (N.to_nat (Z.to_N z)) with (Z.to_nat z) in Run by lia.
   change (blocks ka a 0) with [Z.to_N (tok1 ka a)]. unfold Arr.
   change (btoks [Z.to_N (tok1 ka a)]) with [2;N.to_nat (Z.to_N (tok1 ka a))].
   replace (N.to_nat (Z.to_N (tok1 ka a))) with (Z.to_nat (tok1 ka a)) by lia.
   change (btoks (blocks ka i 0)) with [2;N.to_nat (Z.to_N (tok1 ka i))].
   refine (progress_evstep_trans _ _ _ _ (W _ _ _ _ _ HW _) Run).
   + apply Forall_app. split;[exact HK|repeat constructor;lia].
   + rewrite push_gap,Rear. replace (N.to_nat (Z.to_N (tok1 ka i)-2)) with (Z.to_nat (tok1 ka i)-2) by lia.
     reflexivity.
 - set (j:=2+t). set (x:=Z.to_N (tokJ ka i j)).
   (* The outgoing price is strictly smaller than the incoming one. *)
   destruct (All (S j) ltac:(unfold j;lia)) as (Cap & Z & D).
   destruct (next_gap ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as (Low & Y).
   assert (A:(4098<=x)%N /\ Z.of_N x=tokJ ka i j).
   { pose proof (capK_big ka K). unfold x. lia. }
   destruct A as (A & X).
   assert (HK':Forall (le 2) (Ke++[2;N.to_nat x])).
   { apply Forall_app. split;[exact HK|repeat constructor;lia]. }
   destruct (IH (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r) _ K ltac:(lia)
      Start ltac:(intros h L;apply All;lia) ltac:(lia)
      W HK' HW ltac:(rewrite push_gap,Rear;reflexivity))
     as ((R & B & E & V) & Run).
   fold a P j in R,B,E,V,Run.
   set (b:=exS P (Z.to_N (remT ka a j))) in *.
   set (c:=exN P (Z.to_N (remT ka a j))) in *.
   change (2+S t) with (S j) in (value of z).
   fold a in Z,D,Y. fold z P in Z,D,Y.
   assert (F:(x-2-4-bOf (S P) b)%N=Z.to_N z) by (clear - A P V Y a b j x z;lia).
   rewrite <-F in D.
   destruct (lin3e15_inst.e9_unit P HP b c (x-2-4)%N G (ls l (btoks (blocks ka a t))) r B ltac:(lia) D H)
    as (S1 & _ & U & Q & Path).
   rewrite F in S1,U,Q,Path. rewrite Z2N.id in U,Q by exact Z.
   fold s n in S1,U,Q,Path. rewrite <-(KR_KU _ HP) in U.
   refine (conj (conj Z (conj S1 (conj _ Q))) _);[clear - A F P U V Y a b j n s x z;lia|].
   rewrite !more_block. fold j x.
   change (btoks (x::blocks ka i t)) with ([2;N.to_nat x]++btoks (blocks ka i t)).
   rewrite app_assoc. eapply progress_evstep_trans;[exact Run|]. unfold Arr.
   pose proof (tok_div3 ka K a j ltac:(unfold j;lia) ltac:(unfold expOK,a,j;lia)) as T. fold P in T.
   change (btoks (Z.to_N (tokJ ka a j)::blocks ka a t)) with
    ([2;N.to_nat (Z.to_N (tokJ ka a j))]++btoks (blocks ka a t)).
   rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka a j))) with (6+3*N.to_nat b+N.to_nat c) by (clear - E T;lia).
   exact Path.
Qed.
End lin3e494_follow.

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
