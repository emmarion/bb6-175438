(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e259_to_i38_budget e309_factors_to_numbers e39_to_w08_pow e450_to_xi2_site
 e477_to_f03_head e491_to_e706_join e547_to_h17_limit e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e697_to_e698_second e742_to_v05_band
 e83_to_e89_tokj i04_to_w08_occ.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w48_pow.
Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Notation fl := lin3w08_pow.fl.
Notation val := lin3w08_pow.val.
Notation okf := lin3w08_pow.okf.
Notation UB := lin3w08_pow.UB.
Notation LB := lin3w08_pow.LB.
Notation mulF := lin3w08_pow.mulF.
Notation muU := lin3w08_pow.muU.
Notation muD := lin3w08_pow.muD.
Notation ltT := lin3w08_pow.ltT.
Notation geT := lin3w08_pow.geT.
Notation leF := lin3w08_pow.leF.
Notation p2n := lin3w08_pow.p2n.
Notation val_n := lin3w08_pow.val_n.
Notation shift_bounds := lin3w08_pow.shift_bounds.
Notation mulF_val := lin3w08_pow.mulF_val.
Notation pow_xO := lin3w08_pow.pow_xO.
Notation pow_xI := lin3w08_pow.pow_xI.
Notation muU_ok := lin3w08_pow.muU_ok.
Notation muD_ok := lin3w08_pow.muD_ok.
Notation UB_two := lin3w08_pow.UB_two.
Notation LB_two := lin3w08_pow.LB_two.
Notation lt_two := lin3w08_pow.lt_two.
Notation ge_two := lin3w08_pow.ge_two.
Notation le_bounds := lin3w08_pow.le_bounds.
Notation lamT_low := lin3w08_pow.lamT_low.
Section Width.
Variable W : Z.
Definition cutW (c:Z) : Z := Z.max 0 (Z.log2 c+1-W).
Definition upW (f:fl) : fl := let s:=cutW (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s+1,snd f+s).
Definition dnW (f:fl) : fl := let s:=cutW (fst f) in if s =? 0 then f else (Z.shiftr (fst f) s,snd f+s).
Definition mulUW (f g:fl) : fl := upW (mulF f g).
Definition mulDW (f g:fl) : fl := dnW (mulF f g).
Fixpoint powUW (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powUW f q in mulUW h h | xI q => let h:=powUW f q in mulUW f (mulUW h h) end.
Fixpoint powDW (f:fl) (p:positive) : fl :=
 match p with xH => f | xO q => let h:=powDW f q in mulDW h h | xI q => let h:=powDW f q in mulDW f (mulDW h h) end.
Lemma cutW_n c : 0<=cutW c. Proof. unfold cutW. lia. Qed.
Lemma upW_ok x f : UB x f -> UB x (upW f).
Proof.
 intros ((C & A) & H). unfold upW. destruct (Z.eqb_spec (cutW (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutW_n (fst f)) as S. destruct (shift_bounds (fst f) (cutW (fst f)) C S) as (B1 & _ & B3).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 apply (Z.le_trans _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B3].
Qed.
Lemma dnW_ok x f : LB x f -> LB x (dnW f).
Proof.
 intros ((C & A) & H). unfold dnW. destruct (Z.eqb_spec (cutW (fst f)) 0) as [E|E];[repeat split;assumption|].
 pose proof (cutW_n (fst f)) as S. destruct (shift_bounds (fst f) (cutW (fst f)) C S) as (B1 & B2 & _).
 cbv zeta. split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd].
 rewrite (Z.add_comm (snd f)),Z.pow_add_r,Z.mul_assoc by assumption.
 refine (Z.le_trans _ _ _ _ H). apply Z.mul_le_mono_nonneg_r;[apply p2n|exact B2].
Qed.
Lemma mulUW_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulUW f g).
Proof.
 intros X Y (F & A) (G & B). apply upW_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;assumption.
Qed.
Lemma mulDW_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulDW f g).
Proof.
 intros (F & A) (G & B). apply dnW_ok. destruct (mulF_val f g F G) as (O & E).
 split;[exact O|]. rewrite E. apply Z.mul_le_mono_nonneg;[apply val_n;exact F|exact A|apply val_n;exact G|exact B].
Qed.
Theorem powUW_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powUW f p).
Proof.
 intros X H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powUW]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulUW_ok;[exact X|apply Z.mul_nonneg_nonneg;exact N|exact H|apply mulUW_ok;assumption].
 - rewrite pow_xO. cbn [powUW]. cbv zeta. assert (N:0<=x^Zpos q) by (apply Z.pow_nonneg;exact X).
   apply mulUW_ok;assumption.
 - rewrite Z.pow_1_r. exact H.
Qed.
Theorem powDW_ok x f p : LB x f -> LB (x^Zpos p) (powDW f p).
Proof.
 intro H. induction p as [q IH|q IH|].
 - rewrite pow_xI. cbn [powDW]. cbv zeta. apply mulDW_ok;[exact H|apply mulDW_ok;exact IH].
 - rewrite pow_xO. cbn [powDW]. cbv zeta. apply mulDW_ok;exact IH.
 - rewrite Z.pow_1_r. exact H.
Qed.
End Width.
Definition baseW : Z := 1024.
Definition expW (p:positive) : Z := Zpos (Pos.size p)+128.
Definition upN (f:fl) : fl := upW baseW f.
Definition dnN (f:fl) : fl := dnW baseW f.
Definition mulU (f g:fl) : fl := mulUW baseW f g.
Definition mulD (f g:fl) : fl := mulDW baseW f g.
Definition powU (f:fl) (p:positive) : fl := let w:=expW p in powUW w (upW w f) p.
Definition powD (f:fl) (p:positive) : fl := let w:=expW p in powDW w (dnW w f) p.
Definition nextD (f:fl) : fl := let h:=mulD f (muD f) in mulD h h.
Lemma upN_ok x f : UB x f -> UB x (upN f). Proof. apply upW_ok. Qed.
Lemma dnN_ok x f : LB x f -> LB x (dnN f). Proof. apply dnW_ok. Qed.
Lemma mulU_ok x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (mulU f g). Proof. apply mulUW_ok. Qed.
Lemma mulD_ok x y f g : LB x f -> LB y g -> LB (x*y) (mulD f g). Proof. apply mulDW_ok. Qed.
Theorem powU_ok x f p : 0<=x -> UB x f -> UB (x^Zpos p) (powU f p).
Proof. intros X H. unfold powU. cbv zeta. apply powUW_ok;[exact X|apply upW_ok;exact H]. Qed.
Theorem powD_ok x f p : LB x f -> LB (x^Zpos p) (powD f p).
Proof. intro H. unfold powD. cbv zeta. apply powDW_ok. apply dnW_ok. exact H. Qed.
Lemma nextD_ok x f : 1<=x -> LB x f -> LB (lamNext x) (nextD f).
Proof.
 intros X H. unfold lamNext,nextD. cbv zeta. rewrite Z.pow_2_r.
 apply mulD_ok;(apply mulD_ok;[exact H|apply muD_ok;assumption]).
Qed.
Lemma UB_const c : 0<=c -> UB c (upN (c,0)).
Proof. intro C. apply upN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Lemma LB_const c : 0<=c -> LB c (dnN (c,0)).
Proof. intro C. apply dnN_ok. split;[split;cbn [fst snd];lia|]. unfold val. cbn [fst snd]. change (2^0) with 1. lia. Qed.
Theorem pow_lt l lf p t X : 0<=l -> 0<=t -> UB l lf -> ltT (mulU (powU lf p) (upN (t,0))) X=true -> l^Zpos p*t<2^X.
Proof.
 intros L T U H. refine (lt_two _ _ _ _ H).
 apply mulU_ok;[apply Z.pow_nonneg;exact L|exact T|apply powU_ok;assumption|apply UB_const;exact T].
Qed.
Theorem pow_ge l lf p t X : 0<=t -> LB l lf -> geT (mulD (powD lf p) (dnN (t,0))) X=true -> 2^X<=l^Zpos p*t.
Proof.
 intros T U H. refine (ge_two _ _ _ _ H). apply mulD_ok;[apply powD_ok;exact U|apply LB_const;exact T].
Qed.
Fixpoint lamD (i:nat) : fl := match i with O => dnN (lam2,0) | S j => nextD (lamD j) end.
Theorem lamD_ok i : LB (lamT i) (lamD i).
Proof.
 induction i as [|i IH];[cbn [lamT lamD];apply LB_const;unfold lam2;lia|].
 cbn [lamT lamD]. apply nextD_ok;[apply lamT_low|exact IH].
Qed.
End lin3w48_pow.

Module lin3v06_dates.
Import lin3e35_kap lin3e27_geo lin3e83_law lin3e546_gate lin3e547_product lin3e548_cut lin3e697_power lin3e697_bound lin3e697_bridge lin3i04_start
 lin3e699_guard lin3e699_bound lin3e309_factors lin3e671_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits Z.pow.
Local Transparent Yq pK.
Lemma lam_lo : 2^35991<=lin3e27_geo.lam2^1000.
Proof. rewrite <-(Z.mul_1_r (lin3e27_geo.lam2^1000)). apply (lin3w48_pow.pow_ge _ (lin3w48_pow.dnN (lin3e27_geo.lam2,0)));[discriminate|apply lin3w48_pow.LB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma lam_hi : lin3e27_geo.lam2^1000<=2^35992.
Proof. rewrite <-(Z.mul_1_r (lin3e27_geo.lam2^1000)). apply Z.lt_le_incl. apply (lin3w48_pow.pow_lt _ (lin3w48_pow.upN (lin3e27_geo.lam2,0)));[vm_compute;discriminate|discriminate|apply lin3w48_pow.UB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma pair_lo : 2^73983<=paired^1000.
Proof. rewrite <-(Z.mul_1_r (paired^1000)). apply (lin3w48_pow.pow_ge _ (lin3w48_pow.dnN (paired,0)));[discriminate|apply lin3w48_pow.LB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma pair_hi : paired^1000<=2^73984.
Proof. rewrite <-(Z.mul_1_r (paired^1000)). apply Z.lt_le_incl. apply (lin3w48_pow.pow_lt _ (lin3w48_pow.upN (paired,0)));[vm_compute;discriminate|discriminate|apply lin3w48_pow.UB_const;vm_compute;discriminate|vm_cast_no_check (eq_refl true)]. Qed.
Lemma n1_hi : 0<N1<=2^162.
Proof. split;vm_compute;[reflexivity|discriminate]. Qed.
Lemma n2_lo : 2^87<=N2.
Proof. vm_compute. discriminate. Qed.
Lemma lam_pos : 0<lin3e27_geo.lam2.
Proof. vm_compute. reflexivity. Qed.
Lemma pair_pos : 0<paired.
Proof. vm_compute. reflexivity. Qed.
Lemma mu_range : 1<=muL lin3e27_geo.lam2<=paired.
Proof. split;vm_compute;discriminate. Qed.
Lemma yq_const : 2^90<=1479*1021^3*2^50<=2^91.
Proof. split;vm_compute;discriminate. Qed.
Lemma ck_const : 2^35<=160*1021*256*1021<=2^36.
Proof. split;vm_compute;discriminate. Qed.
Lemma sand_hi lam n e a c P :
 0<lam -> 0<n -> 0<=e -> 0<=a -> 0<=c -> 2^e<=lam^n -> 2^c*lam^a<2^P -> e*a+n*c<n*P.
Proof.
 intros Hl Hn He Ha Hc B H.
 assert (L1:0<lam^a) by (apply Z.pow_pos_nonneg;lia).
 assert (C2:0<2^c) by (apply Z.pow_pos_nonneg;lia).
 assert (P0:0<=P).
 { destruct (Z.lt_ge_cases P 0) as [N|N];[|exact N]. rewrite (Z.pow_neg_r 2 P N) in H. nia. }
 assert (CP:c<P).
 { apply (Z.pow_lt_mono_r_iff 2);[lia|exact P0|]. nia. }
 assert (E:2^P=2^c*2^(P-c)).
 { rewrite <-Z.pow_add_r by (clear - CP Hc;lia). f_equal. lia. }
 rewrite E in H. apply (Z.mul_lt_mono_pos_l _ _ _ C2) in H.
 assert (K:(lam^a)^n<(2^(P-c))^n) by (apply Z.pow_lt_mono_l;lia).
 rewrite <-!Z.pow_mul_r in K by (clear - CP Ha Hn;lia).
 assert (M:(2^e)^a<=(lam^n)^a).
 { apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B]. }
 rewrite <-!Z.pow_mul_r in M by (clear - Ha He Hn;lia). rewrite (Z.mul_comm n a) in M.
 assert (J:2^(e*a)<2^((P-c)*n)) by (revert K M;generalize (lam^(a*n)),(2^(e*a)),(2^((P-c)*n));intros;lia).
 apply Z.pow_lt_mono_r_iff in J;[(clear - J;nia)|(clear;lia)|(clear - CP H Ha He Hl Hn;nia)].
Qed.
Lemma sand_lo lam n e a c P :
 0<lam -> 0<n -> 0<=e -> 0<=a -> 0<=c -> lam^n<=2^e -> 2^P<=2^c*lam^a -> n*P<=e*a+n*c.
Proof.
 intros Hl Hn He Ha Hc B H.
 destruct (Z.le_gt_cases P c) as [N|N];[nia|].
 assert (C2:0<2^c) by (apply Z.pow_pos_nonneg;lia).
 assert (E:2^P=2^c*2^(P-c)).
 { rewrite <-Z.pow_add_r by (clear - Hc N;lia). f_equal. lia. }
 rewrite E in H. apply (Z.mul_le_mono_pos_l _ _ _ C2) in H.
 assert (K:(2^(P-c))^n<=(lam^a)^n).
 { apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact H]. }
 rewrite <-!Z.pow_mul_r in K by (clear - Ha Hn N;lia).
 assert (M:(lam^n)^a<=(2^e)^a).
 { apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B]. }
 rewrite <-!Z.pow_mul_r in M by (clear - Ha He Hn;lia). rewrite (Z.mul_comm n a) in M.
 assert (J:2^((P-c)*n)<=2^(e*a)) by (revert K M;generalize (lam^(a*n)),(2^(e*a)),(2^((P-c)*n));intros;lia).
 apply Z.pow_le_mono_r_iff in J;[(clear - J;nia)|(clear;lia)|(clear - Ha Hc He Hl Hn N;nia)].
Qed.
Lemma four_two k : 4^Z.of_nat k=2^(2*Z.of_nat k).
Proof. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma yq_form k : Yq k 20 5=1479*1021^3*2^50*(87+30*4^Z.of_nat k).
Proof.
 unfold Yq,cqK,uK. rewrite p2_pow.
 change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50. ring.
Qed.
Lemma yq_range k : (3<=k)%nat -> 2^(2*Z.of_nat k+94)<=Yq k 20 5<=2^(2*Z.of_nat k+96).
Proof.
 intro K3. rewrite (yq_form k),!Z.pow_add_r,<-(four_two k) by lia.
 assert (U:4^3<=4^Z.of_nat k) by (apply Z.pow_le_mono_r;lia). change (4^3) with 64 in U.
 destruct yq_const as [A B]. assert (A0:0<=2^90) by (apply Z.pow_nonneg;lia). revert A B U A0.
 assert (E1:2^94=2^90*16) by (vm_compute;reflexivity).
 assert (E2:2^96=2^91*32) by (vm_compute;reflexivity).
 rewrite E1,E2. generalize (1479*1021^3*2^50),(4^Z.of_nat k),(2^90),(2^91). intros y u a b A B U A0.
 split.
 - assert (X:a*(16*u)<=y*(87+30*u)) by (apply Z.mul_le_mono_nonneg;lia). lia.
 - assert (X:y*(87+30*u)<=b*(32*u)) by (apply Z.mul_le_mono_nonneg;(clear - A A0 B U;lia)). lia.
Qed.
Lemma ck_range k : (3<=k)%nat ->
 2^(2*Z.of_nat k+129)<=160*1021*256*1021*Yq k 20 5<=2^(2*Z.of_nat k+132).
Proof.
 intro K3. destruct (yq_range k K3) as [A B]. destruct ck_const as [C D]. assert (C0:0<=2^35) by (apply Z.pow_nonneg;lia).
 replace (2*Z.of_nat k+129) with (35+(2*Z.of_nat k+94)) by lia.
 replace (2*Z.of_nat k+132) with (36+(2*Z.of_nat k+96)) by lia.
 rewrite (Z.pow_add_r 2 35),(Z.pow_add_r 2 36) by (clear - K3;lia).
 assert (Y:0<=2^(2*Z.of_nat k+94)) by (apply Z.pow_nonneg;lia).
 revert A B C D Y C0. generalize (Yq k 20 5),(2^(2*Z.of_nat k+94)),(2^(2*Z.of_nat k+96)),(160*1021*256*1021),(2^35),(2^36).
 intros y a b c d e A B C D Y C0. split;apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma pow4_lin k : (6<=k)%nat -> 16384*(Z.of_nat k-6)<=4^Z.of_nat k.
Proof.
 intro K. induction K as [|k K IH];[vm_compute;discriminate|].
 pose proof (Z.pow_le_mono_r 4 6 (Z.of_nat k) ltac:(lia) ltac:(lia)) as B. change (4^6) with 4096 in B.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma pow4_base k : (6<=k)%nat -> 4096<=4^Z.of_nat k.
Proof. intro K. change 4096 with (4^6). apply Z.pow_le_mono_r;lia. Qed.
Lemma pk_big k : (6<=k)%nat -> 90000*(Z.of_nat k-6)+31399<=pK k.
Proof.
 intro K. pose proof (lin3v05_band.p0_pow k ltac:(lia)) as E. pose proof (pow4_lin k K) as L. pose proof (pow4_base k K) as L2.
 pose proof (Nat2Z.inj_pow 4 k) as EP. change (Z.of_nat 4) with 4 in EP. rewrite <-EP in L,L2.
 unfold pK. revert E L L2. generalize (P0K k),(4^k)%nat. intros p u E L L2. lia.
Qed.
Theorem turn_hi k :
 (6<=k)%nat -> 35991*(Z.of_nat (lastTurn k)+1)+1000*(2*Z.of_nat k+129)<1000*pK k.
Proof.
 intro K. destruct (turn_spec k K) as (R & _ & B).
 assert (Q1:(lastTurn k-1<lastTurn k)%nat) by lia.
 specialize (B _ Q1). unfold turnsOK in B. apply Z.ltb_lt in B. unfold charge in B.
 replace (Z.of_nat (lastTurn k-1+2)) with (Z.of_nat (lastTurn k)+1) in B by lia.
 destruct (ck_range k ltac:(lia)) as [CL _].
 refine (sand_hi lin3e27_geo.lam2 1000 35991 (Z.of_nat (lastTurn k)+1) (2*Z.of_nat k+129) (pK k) lam_pos _ _ _ _ lam_lo _);try lia.
 assert (X:0<=lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+1)) by (apply Z.pow_nonneg;pose proof lam_pos;lia).
 revert B CL X.
 generalize (lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+1)),(Yq k 20 5),(2^(2*Z.of_nat k+129)),(2^pK k).
 intros x y a b B CL X.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x X CL). lia.
Qed.
Theorem turn_lo k :
 (6<=k)%nat -> 1000*pK k<=35992*(Z.of_nat (lastTurn k)+2)+1000*(2*Z.of_nat k+132).
Proof.
 intro K. destruct (turn_spec k K) as (_ & X & _).
 unfold turnsOK in X. apply Z.ltb_ge in X. unfold charge in X.
 replace (Z.of_nat (lastTurn k+2)) with (Z.of_nat (lastTurn k)+2) in X by lia.
 destruct (ck_range k ltac:(lia)) as [_ CH].
 refine (sand_lo lin3e27_geo.lam2 1000 35992 (Z.of_nat (lastTurn k)+2) (2*Z.of_nat k+132) (pK k) lam_pos _ _ _ _ lam_hi _);try lia.
 assert (W:0<=lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+2)) by (apply Z.pow_nonneg;pose proof lam_pos;lia).
 revert X CH W.
 generalize (lin3e27_geo.lam2^(Z.of_nat (lastTurn k)+2)),(Yq k 20 5),(2^(2*Z.of_nat k+132)),(2^pK k).
 intros x y a b B CH W.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x W CH). lia.
Qed.
Lemma half_cases Q : ((Q=2*(Q/2) /\ (Q+1)/2=Q/2) \/ (Q=S (2*(Q/2)) /\ (Q+1)/2=S (Q/2)))%nat.
Proof.
 pose proof (Nat.div_mod_eq Q 2) as E. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as U.
 destruct (Q mod 2)%nat as [|[|r]] eqn:M;[left|right|lia].
 - split;[lia|]. symmetry. apply (Nat.div_unique (Q+1)%nat 2%nat (Q/2)%nat 1%nat);lia.
 - split;[lia|]. symmetry. apply (Nat.div_unique (Q+1)%nat 2%nat (S (Q/2)) 0%nat);lia.
Qed.
Lemma inc_lo Q : 0<=paired^Z.of_nat (Q/2)<=increase Q.
Proof.
 assert (P:0<=paired^Z.of_nat (Q/2)) by (apply Z.pow_nonneg;pose proof pair_pos;lia).
 split;[exact P|].
 assert (E:Q=(2*(Q/2))%nat \/ Q=S (2*(Q/2))) by (destruct (half_cases Q) as [[E _]|[E _]];[left|right];exact E).
 destruct (paid_pair (Q/2)) as [A B]. destruct E as [E|E].
 - rewrite E at 2. rewrite A. lia.
 - rewrite E at 2. rewrite B. destruct mu_range as [M _].
   revert P M. generalize (paired^Z.of_nat (Q/2)),(muL lin3e27_geo.lam2). intros. nia.
Qed.
Lemma inc_hi Q : increase Q<=paired^Z.of_nat ((Q+1)/2).
Proof.
 pose proof (half_cases Q) as E.
 destruct (paid_pair (Q/2)) as [A B]. destruct E as [[E F]|[E F]];rewrite F.
 - rewrite E at 1. rewrite A. lia.
 - rewrite E at 1. rewrite B,Nat2Z.inj_succ,Z.pow_succ_r by lia. destruct mu_range as [_ M].
   assert (P:0<=paired^Z.of_nat (Q/2)) by (apply Z.pow_nonneg;pose proof pair_pos;lia).
   revert P M. generalize (paired^Z.of_nat (Q/2)),(muL lin3e27_geo.lam2),paired. intros. nia.
Qed.
Theorem root_hi k :
 (6<=k)%nat -> 73983*(Z.of_nat (rootDate k)-2)+2000*(2*Z.of_nat k+158)<=2000*pK k.
Proof.
 intro K. pose proof (pk_big k K) as PB.
 destruct (Nat.eq_dec (rootDate k) 0) as [Z0|NZ];[rewrite Z0;lia|].
 set (C:=rootDate k) in *.
 assert (RL:rootLimit k (C-1)).
 { apply (at_cut k C (C-1) ltac:(lia) (root_date k K)). lia. }
 destruct (inc_lo (C-1)) as [I0 IL].
 assert (S:increase (C-1)*2^(199+2*Z.of_nat k)<2^41*base_power k).
 { destruct (Z.lt_ge_cases (increase (C-1)*2^(199+2*Z.of_nat k)) (2^41*base_power k)) as [S|S];[exact S|].
   exfalso.
   exact (proj2 (full_after k (C-1)%nat K (root_lower k (C-1)%nat K (Z.le_trans _ _ _ I0 IL) S)) RL). }
 assert (G:73983*Z.of_nat ((C-1)/2)+1000*(2*Z.of_nat k+199)<1000*(pK k+41)).
 { refine (sand_hi paired 1000 73983 (Z.of_nat ((C-1)/2)) (2*Z.of_nat k+199) (pK k+41) pair_pos _ _ _ _ pair_lo _);try lia.
   unfold base_power in S. rewrite (Z.add_comm (pK k) 41),(Z.pow_add_r 2 41 (pK k)) by (unfold pK;(clear;lia)).
   replace (199+2*Z.of_nat k) with (2*Z.of_nat k+199) in S by lia.
   assert (W:0<=2^(2*Z.of_nat k+199)) by (apply Z.pow_nonneg;lia).
   revert S I0 IL W.
   generalize (increase (C-1)),(paired^Z.of_nat ((C-1)/2)),(2^(2*Z.of_nat k+199)),(2^41*2^pK k).
   intros i p a b S I0 IL W.
   pose proof (Z.mul_le_mono_nonneg_r _ _ a W IL). lia. }
 assert (D:(C-2<=2*((C-1)/2))%nat) by (destruct (half_cases (C-1)) as [[E _]|[E _]];lia).
 revert G D. generalize ((C-1)/2)%nat. intros a G D. lia.
Qed.
Theorem root_lo k :
 (6<=k)%nat -> 2000*pK k<=73984*(Z.of_nat (rootDate k)+1)+2000*(2*Z.of_nat k+171).
Proof.
 intro K. pose proof (pk_big k K) as PB.
 set (C:=rootDate k).
 assert (RL:~rootLimit k C).
 { intro H. apply (at_cut k C C ltac:(lia) (root_date k K)) in H. lia. }
 destruct (inc_lo C) as [I0 IL]. pose proof (inc_hi C) as IH.
 assert (I1:0<=increase C) by lia.
 assert (S:N2*base_power k<increase C*Yq k 20 5*N1).
 { destruct (Z.lt_ge_cases (N2*base_power k) (increase C*Yq k 20 5*N1)) as [S|S];[exact S|].
   exfalso. apply RL. apply full_limit.
   exact (sharp_limit k (increase C) ltac:(lia) ltac:(lia) I1 S). }
 assert (G:1000*(pK k+87)<=73984*Z.of_nat ((C+1)/2)+1000*(2*Z.of_nat k+258)).
 { refine (sand_lo paired 1000 73984 (Z.of_nat ((C+1)/2)) (2*Z.of_nat k+258) (pK k+87) pair_pos _ _ _ _ pair_hi _);try lia.
   unfold base_power in S.
   rewrite (Z.add_comm (pK k) 87),(Z.pow_add_r 2 87 (pK k)) by (unfold pK;lia).
   replace (2*Z.of_nat k+258) with (2*Z.of_nat k+96+162) by lia.
   rewrite (Z.pow_add_r 2 (2*Z.of_nat k+96) 162) by lia.
   destruct (yq_range k ltac:(lia)) as [YL YH]. destruct n1_hi as [N0 NH]. pose proof n2_lo as ML.
   assert (Y0:0<=Yq k 20 5).
   { refine (Z.le_trans _ _ _ _ YL). apply Z.pow_nonneg. clear;lia. }
   assert (B0:0<=2^pK k) by (apply Z.pow_nonneg;(clear;lia)).
   clear IL I0 RL PB.
   revert S IH I1 YH Y0 N0 NH ML B0.
   generalize (increase C),(paired^Z.of_nat ((C+1)/2)),(Yq k 20 5),(2^(2*Z.of_nat k+96)),N1,N2,(2^162),(2^87),(2^pK k).
   intros i p y e n1 n2 e1 e2 b S IH I1 YH Y0 N0 NH ML B0.
   assert (A1:e2*b<=n2*b) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (A2:i*y<=p*e) by (apply Z.mul_le_mono_nonneg;lia).
   assert (A3:i*y*n1<=p*e*e1).
   { apply Z.mul_le_mono_nonneg;try lia;apply Z.mul_nonneg_nonneg;lia. }
   replace (e*e1*p) with (p*e*e1) by ring. lia. }
 assert (D:(2*((C+1)/2)<=C+1)%nat) by (destruct (half_cases C) as [[E F]|[E F]];lia).
 revert G D. generalize ((C+1)/2)%nat. intros a G D. lia.
Qed.
End lin3v06_dates.
