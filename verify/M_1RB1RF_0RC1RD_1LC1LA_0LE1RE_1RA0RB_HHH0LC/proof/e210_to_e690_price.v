(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e131_to_f79_base b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e115_to_e211_gate e126_to_e402_gate e12_to_e12_place
 e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl e21_to_e196_balance e772_bounds_to_bounds full_merge landing e37_to_e127_toti
 e38_to_e239_charge e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count c1_to_s8_bor.
From L3 Require lin3e212_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e212_short.
Import lin3e35_kap lin3s7_blk.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma next_scale ka : (1<=ka)%nat -> P0K (S ka) = (4*P0K ka+11)%nat.
Proof.
 intro K. unfold P0K,lK. replace (S ka-1)%nat with (S (ka-1)) by lia.
 rewrite LpN_S. lia.
Qed.
End lin3e212_short.

Module lin3e213_contact.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round lin3s7_blk
 lin3e107_cfold lin3r19_jump lin3e190_merge.
Local Open Scope nat_scope.
Definition evenF q := FE q tE.
Definition base q := (psi (evenF q) 0 - bias q)%Z.
Definition value q d := (d + base q)%Z.
Definition debt q j h := (Z.of_N (usedFN (evenF q) j j) - Z.of_nat h)%Z.
Lemma base_range q : (-5*Z.of_nat q <= base q <= -2*Z.of_nat q)%Z.
Proof.
 pose proof (cells_fam (FE q tE) 0 (or_introl eq_refl)) as H.
 change (N.of_nat (cellsFN (FE q tE) 0) =
     baseF (FE q tE) + 0 + cellsW (blkN q 0))%N in H.
 pose proof (lin3s9_fresh.cellsW_le (blkN q 0)) as L. rewrite blkN_length in L.
 cbn [baseF tlen tc length] in H. unfold base,evenF,psi,bias. lia.
Qed.
(* Keep the whole register, including its actual gap, when handing
   it to the next word. Neither the word nor the next step needs a
   canonical representative for that gap. *)
Definition holding s B l r c :=
 exists W G n, Rep s W G /\ n+clS s W+N.to_nat G=B /\
 c=cfgS s W l n ([S0]^^(N.to_nat G) *> r).
Lemma pass_word s word len s' B l r c :
 lin3f79_base.StepOKL s word len s' -> holding s B l (word r) c ->
 exists dst, c -[tm]->* dst /\ holding s' (B+len) l r dst.
Proof.
 intros Run (W & G & n & R & <- & ->).
 destruct (lin3f79_base.step_run _ _ _ _ _ _ Run R l n r) as (X & T & m & A & P & E).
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
   unfold Eh,value,base,debt,bias. change (hv []) with 0%Z. unfold evenF in *. lia.
 - unfold mass,cellsFN,scene,evenF. rewrite Nat2N.id. cbn [phiFN].
   rewrite <-lin3d31_orbit.phiE_N. unfold phiE. rewrite <-blkN_eq,N2Nat.id. split;reflexivity.
Qed.
End lin3e213_contact.

Module lin3e213_train.
Import lin3e126_read lin3e17_val lin3e51_wake lin3k_phi lin3b1_jump lin3e93_sweep lin3e107_cfold lin3e136_gap.
Local Open Scope nat_scope.
Definition gap p := 6*Lp p.
Lemma gapZ p : Z.of_nat (gap p)=(2*p4 (S p)-2)%Z.
Proof. unfold gap. rewrite p4_Lp. lia. Qed.
Definition trainMass p := tlenN (dtsN p).
Definition massO p B y := B+trainMass p+(10+y).
Lemma trainMassS p : trainMass (S p) = 6+gap p+trainMass p.
Proof.
 unfold trainMass,gap. cbn [dtsN tlenN].
 rewrite LpN_eq. lia.
Qed.
Lemma mass_formula p :
 (3*Z.of_nat (trainMass p)=8*(p4 p-1)+12*Z.of_nat p)%Z.
Proof.
 induction p as [|p IH];[reflexivity|].
 rewrite trainMassS,fourS. pose proof (gapZ p) as G. rewrite fourS in G. lia.
Qed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
End lin3e213_train.

Module lin3e213_pair.
Import lin3e51_wake lin3e35_kap lin3e20_zone lin3e209_supply.
Local Open Scope nat_scope.
Definition sizeM ka := PEof (PK ka).
Definition countT ka := tsize (P0K ka).
End lin3e213_pair.

Module lin3e214_end.
Import lin3e126_read lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma scale_square p : (10<=p)%nat ->
 1000*(Z.of_nat p+1)*(Z.of_nat p+1)<=p4 p.
Proof.
 induction p as [|p IH];intro P;[lia|].
 destruct (Nat.eq_dec 10 (S p)) as [E|E].
 - rewrite <-E. vm_compute. discriminate.
 - rewrite fourS,Nat2Z.inj_succ. specialize (IH ltac:(lia)). nia.
Qed.
End lin3e214_end.

Module lin3e220_branches.
Import lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition remain q d := Z.to_nat (-d) - cOv q.
End lin3e220_branches.

Module lin3e220_merge.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e35_kap lin3e20_zone
 lin3e212_merge lin3e213_pair lin3e115_entry lin3e92_inv lin3e27_merge lin3e20_asc lin3e9_unit lin3e9_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition billM ka i j := lin3e212_merge.debit (PK ka) (remT ka i j).
Definition gainM ka i j :=
 (128*4^Z.of_nat (PK ka)+1)*remT ka i j+OGc (S (PK ka)) (KR (PK ka)).
(* c : the blanks behind the row in which the new word has settled *)
Definition paidM ka i j rho n c :=
 (rho<LpN (sizeM ka))%N /\ Z.of_N c<=4^Z.of_nat (PK ka) /\
 Z.of_N (demand (PK ka) rho)+Z.of_N c=billM ka i j+4 /\
 3*Z.of_N rho+Z.of_N n+3=gainM ka i j.
Definition mergedM ka l Xs w r rho n c :=
 scene (evenF (sizeM ka)) rho (ls l (btoks Xs)) (N.to_nat n) (w-N.to_nat c) r.
(* The token, debt and remaining gap determine the same register
   at every level, including the first two contacts. *)
Definition mergedMass P r h :=
 Z.to_nat (r+OGc (S P) (KR P)-PEc (S P) (KR P)-7+Z.of_nat h).
Lemma demand_exact P r rho c :
 (rho<LpN (PEof P))%N ->
 psi (FE (PEof P) tE) rho+Z.of_N c=128*4^Z.of_nat P*r+PEc (S P) (KR P)+4 ->
 Z.of_N (demand P rho)+Z.of_N c=lin3e212_merge.debit P r+4.
Proof.
 intros I D. unfold demand,lin3e212_merge.debit.
 rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN (PEof P)-1)%N;lia) (N.le_refl _)).
 rewrite N.sub_diag. lia.
Qed.
Import lin3e93_sweep.
Lemma paid_register P r rho m c h l s :
 (N.to_nat c<=h)%nat -> (rho<LpN (PEof P))%N ->
 Z.of_N (demand P rho)+Z.of_N c=lin3e212_merge.debit P r+4 ->
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) ->
 let q:=PEof P in let d:=lin3e212_merge.debit P r+4-Z.of_nat h in
 holding (KE,[],q,value q d) (mergedMass P r h) l s
   (scene (evenF q) rho l (N.to_nat m) (h-N.to_nat c) s).
Proof.
 intros H I D O q d.
 pose proof (scene_holds q rho (N.to_nat m) (h-N.to_nat c) l s ltac:(unfold q,PEof;lia) I) as A.
 replace (debt q rho (h-N.to_nat c)) with d in A by (unfold d,debt,q,evenF;unfold demand in D;lia).
 replace (mergedMass P r h) with (mass (evenF q) rho (N.to_nat m) (h-N.to_nat c));[exact A|].
 pose proof (used_psi (evenF q) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN q-1)%N;unfold q;lia) (N.le_refl _)) as E.
 rewrite N.sub_diag in E. unfold demand,lin3e212_merge.debit in D.
 unfold mass,mergedMass,evenF,q. unfold evenF,q in E. unfold psi in E,D. lia.
Qed.
Import lin3e104_cst lin3e38_sz lin3e39_sz lin3d25_train lin3d28_dd.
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
 15*(12*Z.of_nat (PK ka)+16+4*remT ka i j)<=352*4^Z.of_nat (PK ka).
(* the contact merge, up to the price at which it is still full *)
Theorem merge_any ka i j l Xs w r s n G :
 (3<=ka)%nat -> wide_band ka i j -> 4^Z.of_nat (PK ka)<=Z.of_nat w ->
 let P:=PK ka in let t:=remT ka i j in
 contactData P t G s n ->
 exists rho m c, paidM ka i j rho m c /\
 Arr l Xs P s n G (train Long P w r) -[tm]->*
 mergedM ka l Xs w r rho m c.
Proof.
 intros K A W P t Data. unfold wide_band in A. fold P t in A.
 destruct (full_merge P t G s n (lin3e38_sz.regP ka K) Data) as (rho & m & c & (I & F & Run) & C).
 { unfold lin3e772_index.chargeAt. pose proof (Z.pow_nonneg 4 (Z.of_nat P)). lia. }
 exists rho,m,c. split.
 - split;[exact I|]. split;[exact F|]. split;[exact (demand_exact P t rho c I (proj2 C))|exact (proj1 C)].
 - specialize (Run (N.of_nat w) (ls l (btoks Xs)) r ltac:(unfold P in F;clear - W F;lia)).
   rewrite Nat2N.id in Run.
   replace (N.to_nat (N.of_nat w-c)) with (w-N.to_nat c)%nat in Run by (clear;lia). exact Run.
Qed.
Lemma band_wide ka i j : bandR ka i j=true -> wide_band ka i j.
Proof.
 unfold bandR,wide_band. intros A. apply Z.leb_le in A.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PK ka)) ltac:(clear;lia)). lia.
Qed.
End lin3e220_merge.

Module lin3e220_choice.
Import lin3t_round lin3k_phi lin3r_rules lin3b1_jump lin3e190_merge lin3e213_contact lin3e212_merge lin3e213_pair lin3e9_inv lin3e220_merge
 lin3e220_branches lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition signedM ka i j w := (billM ka i j+4-Z.of_nat w)%Z.
Definition countM ka i j := Z.to_nat (gainM ka i j-3).
Definition residueM ka i j w := remain (sizeM ka) (signedM ka i j w).
(* The merge gives both the remaining demand and three times the
   current index plus the counter. Overflow uses exactly these two
   quantities, so its walk can start at the merge's actual index. *)
Theorem overflow_merge ka i j rho m c w l Xs r :
 paidM ka i j rho m c ->
 let q:=sizeM ka in let d:=signedM ka i j w in
 (d+Z.of_nat (cOv q)<=0)%Z ->
 mergedM ka l Xs w r rho m c -[tm]->+
 walkS l Xs (N.of_nat (5+countM ka i j))
   (WOv q *> [S0]^^(residueM ka i j w) *> r).
Proof.
 intros (I & _ & D & G) q d O.
 assert (L:N.to_nat rho<Lp q) by (unfold q;rewrite LpN_eq in I;lia).
 pose proof (bc_ovf_x q (N.to_nat rho) l (btoks Xs) (N.to_nat m) (residueM ka i j w) r L) as Run.
 pose proof (usedFN_eq (FE q tE) (N.to_nat rho) (N.to_nat rho)) as Cost. rewrite N2Nat.id in Cost.
 change (Z.of_N (usedFN (FE q tE) rho rho)+Z.of_N c=billM ka i j+4)%Z in D.
 replace (usedF (FE q tE) (N.to_nat rho) (N.to_nat rho)+cOv q+residueM ka i j w)
  with (w-N.to_nat c) in Run by (unfold residueM,remain;fold d q;unfold d,signedM in *;lia).
 pose proof (phiFN_eq (FE q tE) (N.to_nat rho)) as F. rewrite N2Nat.id in F.
 unfold mergedM,scene,evenF. fold q. rewrite F. cbn [phiF fst snd].
 replace (countM ka i j) with (3*N.to_nat rho+N.to_nat m) by (unfold countM;lia).
 rewrite (walkS_chr _ _ _ _ (3+(3*N.to_nat rho+N.to_nat m))) by (rewrite Nat2N.id;lia).
 exact Run.
Qed.
End lin3e220_choice.

Module lin3e221_blocks.
Import lin3e89_tokj lin3e92_crossz lin3e83_law lin3e92_inv.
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
Lemma rem_nonneg ka i j : 3<=ka ->expOK i j -> (0<=remT ka i j)%Z.
Proof.
 intros K E. pose proof (tok_ub ka K i j E) as B.
 rewrite <- (KRv_eq ka K) in B. pose proof (tok_div3 ka K i j E). lia.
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
Import List lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3c3_marker lin3e92_inv lin3e83_law lin3e89_climb lin3e89_tokj lin3e9_unit lin3e205_turn.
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
 pose proof (lin3e221_blocks.rem_nonneg ka (i+2) 2 K ltac:(unfold expOK;lia)).
 pose proof (tok_div3 ka K (i+2) 2 ltac:(unfold expOK;lia)) as D.
 pose proof (tok2_alg ka i K). rewrite (KR_val ka K) in D. unfold paid_gap. lia.
Qed.
Theorem wipe_at ka i v g l r :
 3<=ka -> lin3e78_old.fits ka (S i) -> paid_gap ka i v g ->
 wipe_to ka i v l r (child_gap ka i g l r).
Proof.
 intros H F Pay.
 destruct (pair_turn ka H i F) as (s & n & c & W & _ & B & T & Go).
 unfold paid_gap in Pay.
 set (b:=bOf (S (PK ka)) s).
 set (z:=N.to_nat b+g).
 pose proof (Go l z (mk6 *> r)) as Path.
 replace (Z.to_nat (Z.of_nat z+Z.of_N c-4+room_at ka i)) with (v-2) in Path by lia.
 pose proof (lin3e12_place.level_run (PK ka) t1 s (N.of_nat z) l (N.to_nat n) (mk6 *> r)
   ltac:(unfold PK;lia) (or_intror eq_refl) W ltac:(unfold z,b;lia)) as Run. fold b in Run.
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold child_gap. rewrite <-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat z-b)) with g in Run by (unfold z;lia).
 exact Run.
Qed.
End lin3e484_pre.

Module lin3e448_cross.
Import lin3b1_jump lin3e35_kap lin3e221_blocks lin3e20_asc lin3e92_inv lin3e27_merge lin3d25_train lin3d28_dd.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The last landing of a walk, in front of the gap H: the price is the remainder of token 2+t. *)
Definition arrives ka i t H l r c :=
 let P:=PK ka in let z:=remT ka i (2+t) in (0<=z)%Z /\
 exists a b G, contactOver P H z G a b /\ c=Arr l (blocks ka i t) P a b G r.
Definition before_merge ka i t w l r := arrives ka i t (6*LpN (PK ka)) l (train Long (PK ka) w r).
End lin3e448_cross.

Module lin3e494_follow.
Import lin3r_rules lin3r_round lin3e35_kap lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_inv lin3e484_pre lin3e9_unit lin3e20_asc
  lin3e221_blocks lin3e92_crossz lin3e448_cross lin3e205_turn lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma next_gap ka i j : 3<=ka -> 2<=j -> 2*(S j)<=i+2 ->
 (tokJ ka (i+2) (S j)<tokJ ka i j)%Z /\
 (remT ka (i+2) (S j)=tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))%Z.
Proof.
 intros K J I.
 pose proof (tok_div3 ka K (i+2) j ltac:(unfold expOK;lia)).
 pose proof (tok_div3 ka K (i+2) (S j) ltac:(unfold expOK;lia)).
 pose proof (tokJ_row ka (i+2) j J ltac:(lia)) as T.
 replace (i+2-2) with i in T by lia. lia.
Qed.
(* Each token adds one landing. The price recurrence supplies the
   following gap independently of the argument used for the landing. *)
Definition landings ka i t := forall j, 2<=j<=2+t ->
 (capK ka<=tokJ ka i j)%Z /\ Lands (PK ka) (remT ka i j).
Theorem follow_blocks ka i t l G r :
 3<=ka -> 2*(2+t)<=i+2 -> (2<=tok1 ka i)%Z -> landings ka (i+2) t -> (32*N.of_nat (PK ka)+30<=G)%N ->
 (forall v, wipe_to ka (i+2) (Z.to_nat (tok1 ka i)) l v (before_child ka (i+2) l v)) ->
 exists c, arrives ka (i+2) t G l r c /\
 lin3e13_turn.ready (ls (residual ka (i+2) 2 l) (btoks (blocks ka i t))) ([S0]^^(N.to_nat G) *> r) -[tm]->+ c.
Proof.
 revert G r. induction t as [|t IH];intros G r K I Start All H W;
 set (a:=i+2);set (P:=PK ka);
 assert (HP:2<=P) by (unfold P,PK;lia).
 - destruct (All 2 ltac:(lia)) as (_ & D). fold a P in D. set (z:=remT ka a 2) in *.
   assert (Z:(0<=z)%Z) by (destruct D;lia). rewrite <-(Z2N.id z Z) in D.
   destruct (landing P _ G HP D ltac:(fold P in H;lia)) as (s & n & G1 & C & Run). rewrite Z2N.id in C by exact Z.
   eexists. split;[exact (conj Z (ex_intro _ s (ex_intro _ n (ex_intro _ G1 (conj C eq_refl)))))|].
   specialize (Run (ls l [2;Z.to_nat (tok1 ka a)]) r).
   replace (N.to_nat (Z.to_N z)) with (Z.to_nat z) in Run by lia.
   change (blocks ka a 0) with [Z.to_N (tok1 ka a)]. unfold Arr.
   change (btoks [Z.to_N (tok1 ka a)]) with [2;N.to_nat (Z.to_N (tok1 ka a))].
   replace (N.to_nat (Z.to_N (tok1 ka a))) with (Z.to_nat (tok1 ka a)) by lia.
   eapply evstep_progress_trans;[apply (lin3e13_turn.walk_labels [Z.to_N (tok1 ka i)]);repeat constructor;lia|].
   refine (progress_evstep_trans _ _ _ _ _ Run). cbn [lin3e9_ret.gapsR].
   replace (N.to_nat (Z.to_N (tok1 ka i)-2)) with (Z.to_nat (tok1 ka i)-2) by lia. apply W.
 - set (j:=2+t). set (x:=Z.to_N (tokJ ka i j)).
   (* The outgoing price is strictly smaller than the incoming one. *)
   destruct (All (S j) ltac:(unfold j;lia)) as (Cap & D).
   destruct (next_gap ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as (Low & Y).
   assert (A:(32*Z.of_nat P+32<=Z.of_N x)%Z /\ Z.of_N x=tokJ ka i j).
   { pose proof (capK_L ka K). pose proof (capK_big ka K). pose proof (six_wide P HP). fold P in H0. unfold x. lia. }
   destruct (IH (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r) K ltac:(lia)
      Start ltac:(intros h L;apply All;lia) ltac:(fold P;lia) W)
     as (c0 & (R & b & c & Gb & (B & _ & V & E) & ->) & Run).
   fold a P j in R,B,E,V,Run. fold a P in D,Y. set (z:=remT ka a (S j)) in *.
   assert (Z:(0<=z)%Z) by (destruct D;lia). rewrite <-(Z2N.id z Z) in D.
   destruct (landing P _ G HP D ltac:(fold P in H;lia)) as (s & n & G1 & C & Path). rewrite Z2N.id in C by exact Z.
   eexists. split;[exact (conj Z (ex_intro _ s (ex_intro _ n (ex_intro _ G1 (conj C eq_refl)))))|].
   rewrite !more_block. fold j x.
   change (btoks (x::blocks ka i t)) with (btoks [x]++btoks (blocks ka i t)). rewrite lin3w_wipe.ls_append.
   eapply evstep_progress_trans;[apply (lin3e13_turn.walk_labels [x]);repeat constructor;lia|].
   eapply progress_evstep_trans;[exact Run|]. unfold Arr.
   pose proof (tok_div3 ka K a j ltac:(unfold expOK,a,j;lia)) as T. fold P in T.
   change (btoks (Z.to_N (tokJ ka a j)::blocks ka a t)) with
    ([2;N.to_nat (Z.to_N (tokJ ka a j))]++btoks (blocks ka a t)).
   rewrite lin3w_wipe.ls_append. replace (N.to_nat (Z.to_N (tokJ ka a j))) with (6+3*N.to_nat b+N.to_nat c) by (clear - E T;lia).
   eapply evstep_trans;[exact (lin3e12_place.level_run P _ b Gb _ (N.to_nat c) _ ltac:(lia) (or_intror eq_refl) B ltac:(clear - A V Y Z;lia))|].
   replace (Gb-bOf (S P) b)%N with (Z.to_N z) by (clear - A V Y Z;lia). exact (Path _ r).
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
End lin3e690_price.
