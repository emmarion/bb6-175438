(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e290_to_e549_weight e305_to_e311_small
 e305_to_e568_ratio e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index
 e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit e549_to_i12_two e554_to_e698_cut e565_to_exv_law e585_to_e684_depth e586_to_e762_edge
 e598_to_e622_money e644_to_e648_wide e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e685_to_e687_link
 e697_to_e698_second e697_to_h22_four e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e89_to_e701_range ex6u_to_i31_tower
 f17_to_h93_rows f56_to_xe5_cut h20_to_h30_restart h68_to_x12_v_i40_rows i04_to_v06_grow v06_to_v06_dates.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f61_ages.
Import lin3e550_first lin3e573_order lin3e584_row lin3e584_plan lin3e586_orbit lin3e616_small lin3e597_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e566_law.thirdBase lin3e566_weight.childWeight.
Lemma fourth_account k : 6<=k ->
 totalR (firstAccount k)=capital (profile k 0) (amount k 0).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 exact (proj2 (proj2 (proj2 (start_link k x y ltac:(lia) X Y)))).
Qed.
End lin3f61_ages.

Module lin3i46_rows.
Import lin3e39_inst lin3e685_cost lin3e586_orbit lin3e38_lvl lin3e566_weight.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund.
Lemma account_step k z : (6<=k)%nat -> (S z+6<=k)%nat ->
 totalR (accountAt k (S z))=childWeight (PL k (S (S (S (S z))))) (lamT (S (S (S z)))) (totalR (accountAt k z)).
Proof.
 intros K Zk. pose proof (all_prices k z (k-6-z) K ltac:(lia)) as (P & L & _).
 replace (z+3)%nat with (S (S (S z))) in * by lia.
 change (accountAt k (S z)) with (advanceRow (accountAt k z)).
 unfold advanceRow. cbn [totalR]. rewrite P,L. reflexivity.
Qed.
Local Open Scope nat_scope.
Local Opaque lamT kapT.
End lin3i46_rows.

Module lin3h87_block.
Import lin3e309_factors lin3e83_law lin3e35_kap lin3e27_geo lin3e223_place lin3e514_deficit lin3e549_second lin3e547_product lin3e92_inv lin3e302_pure
 lin3h78_sharp.
Local Open Scope Z_scope.
Definition unit2 ka :=
 let x2:=4^Z.of_nat (upperP ka) in let a:=4^Z.of_nat (PK ka) in let w:=base_power ka in
 (x2*x2*x2)*((a*a*a)*(w*w*w)).
Definition KLO2 ka := fLo lam2*((muL lam2*lam2^2)*(mLo*((17*Yq ka 20 5)*9600))).
Definition KHI2 ka := fHi lam2*((muL lam2*lam2^2)*(mHi*((17*Yq ka 20 5)*9601))).
Theorem base_bracket ka : (6<=ka)%nat -> 2^9<=base_power ka ->
 KLO2 ka*unit2 ka<=basePrice ka<=KHI2 ka*unit2 ka.
Proof.
 intros K W. assert (K3:(3<=ka)%nat) by lia.
 pose proof (bq_bracket ka W) as HBq. pose proof (magnify_bracket ka K3) as Mg. cbv zeta in HBq,Mg.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 assert (Y:0<=17*Yq ka 20 5) by (assert (0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;auto;lia);lia).
 pose proof (factor_bracket (upperP ka) lam2 ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)
   ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)) as F2.
 cbv zeta in F2.
 assert (C2:0<=muL lam2*lam2^2) by (vm_compute;discriminate).
 assert (L2:0<=fLo lam2) by (vm_compute;discriminate).
 assert (M0:0<=mLo) by (vm_compute;discriminate).
 unfold KLO2,KHI2,unit2. cbv zeta.
 replace (basePrice ka) with (factor (upperP ka) lam2*((muL lam2*lam2^2)*startMass ka))
   by (unfold basePrice;generalize (factor (upperP ka) lam2) (muL lam2) (lam2^2) (startMass ka);intros;ring).
 rewrite (start_form ka K).
 set (x2:=4^Z.of_nat (upperP ka)) in *.
 set (a:=4^Z.of_nat (PK ka)) in *. set (w:=base_power ka) in *.
 assert (X2:0<=x2*x2*x2) by (unfold x2;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xa:0<=a*a*a) by (unfold a;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (Xw:0<=w*w*w) by (unfold w,base_power;repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;(clear;lia)).
 assert (N96:0<=9600) by lia.
 pose proof (scale_bracket _ _ _ (17*Yq ka 20 5) _ _ _ _ _ M0 Xa Y N96 Xw Mg HBq) as S1.
 assert (P1:0<=mLo*(17*Yq ka 20 5*9600)) by (apply Z.mul_nonneg_nonneg;(clear - M0 Y;lia)).
 assert (Q1:0<=a*a*a*(w*w*w)) by (apply Z.mul_nonneg_nonneg;assumption).
 exact (scale_bracket _ _ _ (muL lam2*lam2^2) _ _ _ _ _ L2 X2 C2 P1 Q1 F2 S1).
Qed.
Lemma chain3 x3 x2 a w : x3=65536*x2^4 -> x2=65536*a^4 -> a=16*w^4 ->
 x3=68719476736*((x2*x2*x2)*((a*a*a)*(w*w*w))*w).
Proof.
 intros E3 E2 Ea.
 assert (A2:x3=65536*(x2*x2*x2)*x2) by (rewrite E3;ring).
 assert (A3:x2=65536*(a*a*a)*a) by (rewrite E2;ring).
 assert (A4:a=16*(w*w*w)*w) by (rewrite Ea;ring).
 clear E3 E2 Ea. rewrite A2. clear A2. revert A3 A4.
 generalize (x2*x2*x2) (a*a*a) (w*w*w). intros c2 ca cw A3 A4.
 rewrite A3 at 1. rewrite A4 at 1. ring.
Qed.
Lemma top_unit2 ka : 4^Z.of_nat (upstairs ka)=68719476736*(unit2 ka*base_power ka).
Proof.
 unfold unit2. cbv zeta. apply chain3.
 - exact (pow_next (upperP ka)).
 - exact (pow_next (PK ka)).
 - exact (base_four ka).
Qed.
Lemma unit2_nonneg ka : 0<=unit2 ka.
Proof. unfold unit2,base_power. cbv zeta. repeat apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
End lin3h87_block.

Module lin3w11_mass.
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e39_inst lin3e83_law lin3e309_factors lin3e549_second lin3e549_curve lin3e566_weight lin3e302_slope
 lin3e302_pure.
Local Open Scope Z_scope.
Local Opaque lin3e305_room.row_scale root_power lin3e547_product.startMass pK lin3e549_normal.accepts lin3e554_source.initialUpper factor basePrice
 base_power.
Fixpoint massR (k j:nat) : Z :=
 match j with O => basePrice k | S i => childWeight (PL k (S (S i))) (lamT (S i)) (massR k i) end.
Fixpoint unitR (k j:nat) : Z :=
 match j with O => lin3h87_block.unit2 k | S i => (4^Z.of_nat (PL k (S (S i))))^3*unitR k i end.
Fixpoint KU (k j:nat) : Z :=
 match j with O => lin3h87_block.KHI2 k | S i => 2^34*lamT (S i)^15*KU k i end.
Fixpoint KL (k j:nat) : Z :=
 match j with O => lin3h87_block.KLO2 k | S i => 2^24*1022*lamT (S i)^15*KL k i end.
Definition cR (j:nat) : Z := 2^(36+16*Z.of_nat j).
Fixpoint ev (p:list Z) (t:Z) : Z := match p with nil => 0 | cons a q => a+t*ev q t end.
Fixpoint pad (p q:list Z) : list Z := match p,q with nil,_ => q | _,nil => p | cons a p',cons b q' => cons (a+b) (pad p' q') end.
Definition psc (c:Z) (p:list Z) := List.map (Z.mul c) p.
Fixpoint pmu (p q:list Z) : list Z := match p with nil => nil | cons a p' => pad (psc a q) (cons 0 (pmu p' q)) end.
Fixpoint ppo (p:list Z) (n:nat) : list Z := match n with O => cons 1 nil | S m => pmu p (ppo p m) end.
Lemma ev_pad p : forall q t,ev (pad p q) t=ev p t+ev q t.
Proof. induction p as [|a p IH];intros [|b q] t;cbn [pad ev];try rewrite IH;ring. Qed.
Lemma ev_psc c p t : ev (psc c p) t=c*ev p t.
Proof. induction p as [|a p IH];cbn [psc List.map ev];[ring|]. unfold psc in IH. rewrite IH. ring. Qed.
Lemma ev_pmu p : forall q t,ev (pmu p q) t=ev p t*ev q t.
Proof. induction p as [|a p IH];intros q t;cbn [pmu ev];[ring|]. rewrite ev_pad,ev_psc. cbn [ev]. rewrite IH. ring. Qed.
Lemma ev_ppo p n t : ev (ppo p n) t=ev p t^Z.of_nat n.
Proof.
 induction n as [|n IH];[cbn [ppo ev];change (Z.of_nat 0) with 0;rewrite Z.pow_0_r;ring|].
 cbn [ppo]. rewrite ev_pmu,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma ev_nn p t : 0<=t -> List.forallb (Z.leb 0) p=true -> 0<=ev p t.
Proof.
 intro T. induction p as [|a p IH];intro H;cbn [ev];[lia|]. cbn [List.forallb] in H. apply andb_prop in H. destruct H as [A B].
 apply Z.leb_le in A. pose proof (Z.mul_nonneg_nonneg _ _ T (IH B)). lia.
Qed.
Definition pk (c:Z) : list Z := cons c nil.
Definition pl : list Z := cons 1048576 (cons 1 nil).
Definition pmn (p q:list Z) := pad p (psc (-1) q).
Lemma ev_pmn p q t : ev (pmn p q) t=ev p t-ev q t.
Proof. unfold pmn. rewrite ev_pad,ev_psc. ring. Qed.
Lemma ev_pk c t : ev (pk c) t=c. Proof. unfold pk. cbn [ev]. ring. Qed.
Definition pm := pmn (psc 4 pl) (pk 3).
Definition pN := pmu (pmu pl pm) (pmu pl pm).
Definition pspr := pmu (pad (psc 4 pl) (pk 1)) (pad (pmu pl pm) (pk 1)).
Definition pC3 := psc 262144 (pmu (pmn pN (pk 1)) (pmn (pmu pl (ppo pm 3)) (pmu pm pm))).
Definition pC2 := psc 2048 (pmu (pmn pN (pk 1)) (pmu (pad (pk 1) (psc 4 pl)) (pmu pm pm))).
Definition pC1 := psc 128 (pmu (pmu pm pm) (pmn pN (pk 1))).
Definition pC0 := pad (pad (pmu pl (ppo pm 3)) (pmu (pad (pk 1) (psc 4 pl)) (pmu pm pm))) (pmu (psc 4 pm) pN).
Lemma ev_l l : ev pl (l-1048576)=l. Proof. unfold pl. cbn [ev]. ring. Qed.
Lemma ev_m l : ev pm (l-1048576)=muL l. Proof. unfold pm,muL. rewrite ev_pmn,ev_psc,ev_pk,ev_l. reflexivity. Qed.
Lemma ev_N l : ev pN (l-1048576)=lamNext l. Proof. unfold pN,lamNext. rewrite !ev_pmu,ev_l,ev_m. ring. Qed.
Lemma ev_spr l : ev pspr (l-1048576)=spread l.
Proof. unfold pspr,spread. rewrite ev_pmu,!ev_pad,ev_psc,ev_pmu,ev_pk,ev_l,ev_m. reflexivity. Qed.
Lemma ev_C3 l : ev pC3 (l-1048576)=lin3h78_sharp.C3 l.
Proof. unfold pC3,lin3h78_sharp.C3. rewrite ev_psc,ev_pmu,!ev_pmn,ev_pk,ev_N,!ev_pmu,ev_ppo,ev_l,ev_m. reflexivity. Qed.
Lemma ev_C2 l : ev pC2 (l-1048576)=lin3h78_sharp.C2n l.
Proof. unfold pC2,lin3h78_sharp.C2n. rewrite ev_psc,ev_pmu,ev_pmn,ev_pk,ev_N,!ev_pmu,ev_pad,ev_psc,ev_pk,ev_l,ev_m. reflexivity. Qed.
Lemma ev_C1 l : ev pC1 (l-1048576)=lin3h78_sharp.C1n l.
Proof. unfold pC1,lin3h78_sharp.C1n. rewrite ev_psc,!ev_pmu,ev_pmn,ev_pk,ev_N,ev_m. reflexivity. Qed.
Lemma ev_C0 l : ev pC0 (l-1048576)=lin3h78_sharp.C0 l.
Proof. unfold pC0,lin3h78_sharp.C0. rewrite !ev_pad,!ev_pmu,ev_ppo,ev_pad,!ev_psc,ev_pk,ev_N,ev_l,ev_m. reflexivity. Qed.
Lemma high_poly l : 2^20<=l -> lin3h78_sharp.fHi l<=2^32*l^11.
Proof.
 intro L. change (2^20) with 1048576 in L. assert (T:0<=l-1048576) by lia.
 pose proof (ev_nn (pmn (psc (2^32) (ppo pl 11)) (pmu pspr (pad pC3 pC0))) _ T ltac:(vm_compute;reflexivity)) as H.
 rewrite ev_pmn,ev_psc,ev_ppo,ev_pmu,ev_pad,ev_spr,ev_C3,ev_C0,ev_l in H. apply Z.le_0_sub. exact H.
Qed.
Lemma low_poly l : 2^20<=l -> 2^22*1023*l^11<=lin3h78_sharp.fLo l.
Proof.
 intro L. change (2^20) with 1048576 in L. assert (T:0<=l-1048576) by lia.
 pose proof (ev_nn (pmn (pmu pspr (pmn (pmn pC3 pC2) pC1)) (psc (2^22*1023) (ppo pl 11))) _ T ltac:(vm_compute;reflexivity)) as H.
 rewrite !ev_pmn,ev_psc,ev_ppo,ev_pmu,!ev_pmn,ev_spr,ev_C3,ev_C2,ev_C1,ev_l in H. apply Z.le_0_sub. exact H.
Qed.
Lemma cube_low l : 2^20<=l -> 0<=l^3 /\ 1023*(4*l^4)<=1024*(muL l*l^3) /\ muL l*l^3<=4*l^4.
Proof.
 intro L. change (2^20) with 1048576 in L. assert (A:0<=l^3) by (apply Z.pow_nonneg;lia).
 replace (l^4) with (l*l^3) by ring. unfold muL. split;[exact A|]. split;nia.
Qed.
Lemma step_high P l V : 2^20<=l -> 0<=V -> childWeight P l V<=2^34*l^15*((4^Z.of_nat P)^3*V).
Proof.
 intros L V0. assert (L0:0<=l) by (revert L;change (2^20) with 1048576;lia). destruct (cube_low l L) as (A & _ & B).
 assert (M:0<=muL l) by (unfold muL;revert L;change (2^20) with 1048576;lia).
 assert (N:1<=lamNext l) by (unfold lamNext;revert L M;unfold muL;change (2^20) with 1048576;nia).
 assert (S:0<=spread l) by (unfold spread;apply Z.mul_nonneg_nonneg;[lia|]; pose proof (Z.mul_nonneg_nonneg _ _ L0 M);lia).
 pose proof (proj2 (lin3h78_sharp.factor_bracket P l L0 M N S)) as F. cbv zeta in F.
 unfold childWeight. pose proof (high_poly l L) as H.
 replace (4^Z.of_nat P*4^Z.of_nat P*4^Z.of_nat P) with ((4^Z.of_nat P)^3) in F by ring.
 assert (X:0<=(4^Z.of_nat P)^3) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 set (x:=(4^Z.of_nat P)^3) in *. set (f:=factor P l) in *. clearbody x f.
 assert (Q:0<=muL l*(l^3*V)) by (apply Z.mul_nonneg_nonneg;[exact M|apply Z.mul_nonneg_nonneg;assumption]).
 apply (Z.le_trans _ (2^32*l^11*x*(muL l*(l^3*V)))).
 - apply Z.mul_le_mono_nonneg_r;[exact Q|]. refine (Z.le_trans _ _ _ F _). apply Z.mul_le_mono_nonneg_r;assumption.
 - replace (2^34*l^15*(x*V)) with ((2^32*l^11*x*V)*(4*l^4)) by (change (2^34) with (4*2^32);ring).
   replace (2^32*l^11*x*(muL l*(l^3*V))) with ((2^32*l^11*x*V)*(muL l*l^3)) by ring.
   apply Z.mul_le_mono_nonneg_l;[|exact B].
   apply Z.mul_nonneg_nonneg;[|exact V0]. apply Z.mul_nonneg_nonneg;[|exact X]. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
Lemma step_low P l V : 2^20<=l -> 0<=V -> 2^24*1022*l^15*((4^Z.of_nat P)^3*V)<=childWeight P l V.
Proof.
 intros L V0. assert (L0:0<=l) by (revert L;change (2^20) with 1048576;lia). destruct (cube_low l L) as (A & B & _).
 assert (M:0<=muL l) by (unfold muL;revert L;change (2^20) with 1048576;lia).
 assert (N:1<=lamNext l) by (unfold lamNext;revert L M;unfold muL;change (2^20) with 1048576;nia).
 assert (S:0<=spread l) by (unfold spread;apply Z.mul_nonneg_nonneg;[lia|]; pose proof (Z.mul_nonneg_nonneg _ _ L0 M);lia).
 pose proof (proj1 (lin3h78_sharp.factor_bracket P l L0 M N S)) as F. cbv zeta in F.
 unfold childWeight. pose proof (low_poly l L) as H.
 replace (4^Z.of_nat P*4^Z.of_nat P*4^Z.of_nat P) with ((4^Z.of_nat P)^3) in F by ring.
 assert (X:0<=(4^Z.of_nat P)^3) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 set (x:=(4^Z.of_nat P)^3) in *. set (f:=factor P l) in *. clearbody x f.
 assert (Q:0<=muL l*(l^3*V)) by (apply Z.mul_nonneg_nonneg;[exact M|apply Z.mul_nonneg_nonneg;assumption]).
 apply (Z.le_trans _ (2^22*1023*l^11*x*(muL l*(l^3*V)))).
 - assert (E0:0<=2^12*l^11*x*V) by (apply Z.mul_nonneg_nonneg;[|exact V0];apply Z.mul_nonneg_nonneg;[|exact X];apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (I0:0<=l^4) by (apply Z.pow_nonneg;exact L0).
   replace (2^24*1022*l^15*(x*V)) with ((2^12*l^11*x*V)*(1022*1024*(4*l^4))) by (change (2^24) with (4*1024*2^12);ring).
   replace (2^22*1023*l^11*x*(muL l*(l^3*V))) with ((2^12*l^11*x*V)*(1023*(1024*(muL l*l^3)))) by (change (2^22) with (1024*2^12);ring).
   apply Z.mul_le_mono_nonneg_l;[exact E0|]. lia.
 - apply Z.mul_le_mono_nonneg_r;[exact Q|]. refine (Z.le_trans _ _ _ _ F). apply Z.mul_le_mono_nonneg_r;assumption.
Qed.
Lemma lam_big i : 2^20<=lamT i.
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. cbn [lamT]. unfold lamNext,muL. change (2^20) with 1048576 in *. nia.
Qed.
Lemma lam_nn i : 0<=lamT i. Proof. pose proof (lin3w08_pow.lamT_low i). lia. Qed.
Lemma unitR_nn k j : 0<=unitR k j.
Proof.
 induction j as [|j IH];cbn [unitR];[apply lin3h87_block.unit2_nonneg|].
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;apply Z.pow_nonneg;lia|exact IH].
Qed.
Theorem size_unit k j : 4^Z.of_nat (PL k (S (S j)))=cR j*unitR k j*base_power k.
Proof.
 induction j as [|j IH].
 - cbn [unitR]. pose proof (lin3h87_block.top_unit2 k) as E. change (lin3e514_deficit.upstairs k) with (PL k 2) in E.
   rewrite E. unfold cR. change (2^(36+16*Z.of_nat 0)) with 68719476736. ring.
 - change (PL k (S (S (S j)))) with (Pnx (PL k (S (S j)))). rewrite lin3h78_sharp.pow_next. cbn [unitR].
   assert (C:cR (S j)=65536*cR j).
   { unfold cR. replace (36+16*Z.of_nat (S j)) with (16+(36+16*Z.of_nat j)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
   rewrite C. revert IH. generalize (4^Z.of_nat (PL k (S (S j)))). intros X E.
   replace (X^4) with (X^3*X) by ring. rewrite E at 2. ring.
Qed.
Lemma massR_pos k j : (6<=k)%nat -> 0<massR k j.
Proof.
 intro K. induction j as [|j IH];cbn [massR];[exact (base_positive k K)|].
 exact (lin3e598_upper.child_positive _ _ _ (lin3e40_w4.lamT_ge _) IH).
Qed.
Lemma KU_nn k j : (6<=k)%nat -> 2^9<=base_power k -> 0<=KU k j.
Proof.
 intros K W. induction j as [|j IH];cbn [KU].
 - unfold lin3h87_block.KHI2. assert (Y:0<Yq k 20 5) by (apply lin3e92_inv.Yq_pos;[lia|lia|unfold lin3e92_inv.expOK;lia]).
   apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|]. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|].
   apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia].
 - apply Z.mul_nonneg_nonneg;[|exact IH]. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;apply lam_nn].
Qed.
Theorem mass_bracket k j : (6<=k)%nat -> 2^9<=base_power k -> KL k j*unitR k j<=massR k j<=KU k j*unitR k j.
Proof.
 intros K W. induction j as [|j [IL IH]];[exact (lin3h87_block.base_bracket k K W)|]. cbn [massR unitR KU KL].
 pose proof (Z.lt_le_incl _ _ (massR_pos k j K)) as V. set (P:=PL k (S (S j))). pose proof (lam_big (S j)) as L.
 assert (X:0<=(4^Z.of_nat P)^3) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 assert (I:0<=lamT (S j)^15) by (apply Z.pow_nonneg;apply lam_nn).
 split.
 - refine (Z.le_trans _ _ _ _ (step_low P _ _ L V)).
   replace (2^24*1022*lamT (S j)^15*KL k j*((4^Z.of_nat P)^3*unitR k j)) with (2^24*1022*lamT (S j)^15*((4^Z.of_nat P)^3*(KL k j*unitR k j))) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|exact I]|]. apply Z.mul_le_mono_nonneg_l;assumption.
 - refine (Z.le_trans _ _ _ (step_high P _ _ L V) _).
   replace (2^34*lamT (S j)^15*KU k j*((4^Z.of_nat P)^3*unitR k j)) with (2^34*lamT (S j)^15*((4^Z.of_nat P)^3*(KU k j*unitR k j))) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|exact I]|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
End lin3w11_mass.

Module lin3w11_rows.
Import lin3e41_tow lin3e9_unit lin3e27_geo lin3e39_inst lin3e227_upper lin3e437_six lin3e554_source lin3e584_row lin3e786_switch lin3e786_test
 lin3e570_row lin3e659_bound lin3e695_turn lin3e663_drift lin3e768_choose lin3f57_third lin3e653_start lin3e565_tail lin3e763_facts lin3e648_wide
 lin3e586_orbit lin3e318_ratio lin3e641_begin lin3e555_order lin3e573_order lin3e586_gain lin3e653_find lin3e653_site lin3e38_lvl lin3e40_w4
 lin3e41_fin lin3e305_room lin3e698_second lin3e309_factors lin3e568_cut lin3e302_test lin3e304_many lin3f61_toll lin3i04_rows lin3i23_rows
 lin3i46_rows lin3e566_law lin3e549_second lin3f61_ages lin3w11_mass.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lam2 initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX
 horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA valueAt rowPrice rowFund lin3e729_caller.returnFields
 lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt fourthAge lamT kapT basePrice base_power thirdBase KU KL
 unitR cR tollL Z.pow.
Definition topN k j : Z := (lamT (S j)-1)*cR j*base_power k.
Definition safeN k j h : Prop := 4097*(gainAt (lamT (S j)) h (h/2)*KU k j)<=1024*topN k j.
Definition zeroN k j u : Prop := 4096*(lamT (S j)^Z.of_nat u*KU k j)<=4095*(8*topN k j).
Definition highN k j u i : Prop := 16*(lamT (S j)*cR j*base_power k)<=gainAt (lamT (S j)) u i*KL k j.
Definition isRow k j d r : Prop :=
 LvD d /\ dlam d=lamT (S j) /\ dkap d=kapT k (S j) /\ dP d=PL k (S (S j)) /\ vL (dlam d) (dkap d) r=massR k j.
Lemma mass_profile k z : (6<=k)%nat -> (z+6<=k)%nat -> massR k (S (S z))=totalR (accountAt k z).
Proof.
 intro K. induction z as [|z IH];intro Z0;[reflexivity|].
 rewrite (lin3i46_rows.account_step k z K ltac:(lia)),<-(IH ltac:(lia)). reflexivity.
Qed.
Theorem row_second k : (6<=k)%nat -> isRow k 0 (secondD k) (initialUpper k).
Proof.
 intro K. split;[exact (proj1 (proj1 (lin3e726_cap.second_ready k K)))|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (lin3i12_two.second_start k K).
Qed.
Theorem row_third k : (6<=k)%nat -> isRow k 1 (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. split;[exact (lvg4_K k ltac:(lia))|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (lin3f61_toll.third_start k K).
Qed.
Theorem row_profile k z : (6<=k)%nat -> (z+6<=k)%nat -> isRow k (S (S z)) (profile k z) (amount k z).
Proof.
 intros K Z0. pose proof (proj1 (profiles k z K ltac:(lia))) as D. split;[exact D|].
 destruct z as [|z].
 - destruct (fourth_credit6 k (k-6) ltac:(lia)) as (P & Lm & C & _). split;[exact Lm|]. split;[exact C|]. split;[exact P|].
   rewrite (mass_profile k 0 K Z0). exact (eq_sym (fourth_account k K)).
 - pose proof (generated_facts k (S z) (k-6-S z) ltac:(lia) ltac:(lia)) as F.
   destruct (proj1 (proj1 F)) as (P & Lm & C & _). split;[exact Lm|]. split;[exact C|]. split;[exact P|].
   rewrite (mass_profile k (S z) K Z0). exact (eq_sym (account_capital k (S z) (k-6-S z) ltac:(lia) ltac:(lia))).
Qed.
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. Qed.
Lemma scale_up (a b g V K0 U T:Z) : 0<=a -> 0<=U -> 0<=g -> V<=K0*U -> a*(g*K0)<=b*T -> a*(g*V)<=b*(T*U).
Proof.
 intros A U0 G HV H. apply (Z.le_trans _ (a*(g*(K0*U)))).
 - apply Z.mul_le_mono_nonneg_l;[exact A|]. apply Z.mul_le_mono_nonneg_l;assumption.
 - replace (a*(g*(K0*U))) with (a*(g*K0)*U) by ring. replace (b*(T*U)) with (b*T*U) by ring. apply Z.mul_le_mono_nonneg_r;assumption.
Qed.
Lemma mass_up k j g a b : (6<=k)%nat -> 0<=a -> 0<=g -> a*(g*KU k j)<=b*topN k j ->
 a*(g*massR k j)<=b*((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
Proof.
 intros K A G H. pose proof (proj2 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (scale_up a b g _ _ _ _ A (unitR_nn k j) G B H) as R. rewrite (size_unit k j).
 unfold topN in R. replace ((lamT (S j)-1)*(cR j*unitR k j*base_power k)) with ((lamT (S j)-1)*cR j*base_power k*unitR k j) by ring. exact R.
Qed.
Lemma size_ge k j : (6<=k)%nat -> (976<=PL k (S (S j)))%nat.
Proof. intro K. exact (proj1 (regPL k (S (S j)) ltac:(lia))). Qed.
Lemma size_pow n : (976<=n)%nat -> 65536*(Z.of_nat n+2)<4^Z.of_nat n.
Proof.
 intro N. induction N as [|n N IH];[vm_compute;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma top_room t X p : 1<=t -> 0<=p -> 65536*(p+2)<X -> 1024*(t*X)<4097*(t*((X-(12*p+16))/4+1)).
Proof.
 intros T P0 H. pose proof (Z.mul_succ_div_gt (X-(12*p+16)) 4 ltac:(lia)) as D.
 set (q:=(X-(12*p+16))/4) in *. clearbody q. assert (E:1024*X<4097*(q+1)) by lia.
 replace (1024*(t*X)) with (t*(1024*X)) by ring. replace (4097*(t*(q+1))) with (t*(4097*(q+1))) by ring.
 apply Z.mul_lt_mono_pos_l;lia.
Qed.
Lemma safe_core k j h : (6<=k)%nat -> safeN k j h -> gainAt (lamT (S j)) h (h/2)*massR k j<threshold k (S j).
Proof.
 intros K S0. pose proof (lamT_ge (S j)) as L.
 pose proof (mass_up k j _ 4097 1024 K ltac:(lia) (gain_nn _ h (h/2) L) S0) as M.
 pose proof (top_room (lamT (S j)-1) _ (Z.of_nat (PL k (S (S j)))) ltac:(lia) (Nat2Z.is_nonneg _) (size_pow _ (size_ge k j K))) as R.
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. unfold threshold,vL. cbv zeta.
 revert M R Kp. generalize (gainAt (lamT (S j)) h (h/2)*massR k j) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j))))
  ((lamT (S j)-1)*((4^Z.of_nat (PL k (S (S j)))-(12*Z.of_nat (PL k (S (S j)))+16))/4+1)) (kapT k (S j)). clear. intros. lia.
Qed.
Lemma mass_low k j u i : (6<=k)%nat -> highN k j u i ->
 16*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=gainAt (lamT (S j)) u i*massR k j.
Proof.
 intros K H. pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i (lamT_ge (S j))) as G. rewrite (size_unit k j). unfold highN in H.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C. refine (Z.le_trans _ _ _ _ A).
 replace (gainAt (lamT (S j)) u i*(KL k j*unitR k j)) with (gainAt (lamT (S j)) u i*KL k j*unitR k j) by ring.
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) C). ring.
Qed.
Theorem row_high k j d r u i : (6<=k)%nat -> isRow k j d r -> (i<=u)%nat -> highN k j u i -> tollL (dP d)<=valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. apply (lin3i43_cut.toll_at d r u i (massR k j) D).
 - rewrite Ep. exact (regPL k _ ltac:(lia)).
 - rewrite El. exact (lamT_ge _).
 - rewrite El,Ek,Ep. exact (lin3i23_rows.all_constant k (S j) ltac:(lia)).
 - exact I.
 - exact Em.
 - rewrite El,Ep. exact (mass_low k j u i K H).
Qed.
Lemma half_le u : (u/2<=u)%nat. Proof. apply Nat.div_le_upper_bound;lia. Qed.
Theorem row_paid k j d r u : (6<=k)%nat -> isRow k j d r -> highN k j u (u/2) -> tollL (dP d)<=rowPrice d r u.
Proof. intros K R H. exact (row_high k j d r u (u/2) K R (half_le u) H). Qed.
Theorem second_safe k h : (6<=k)%nat -> safeN k 0 h -> lin3e549_normal.accepts k h.
Proof. intros K S0. exact (lin3e698_cut.small_test lam3 h (h/2) (basePrice k) (threshold k 1) (lamT_ge 1) (half_le h) (safe_core k 0 h K S0)). Qed.
Lemma fits_of l T V n a : 2<=l -> (n<=a)%nat -> gainAt l a n*V<T -> fits_weight l T V n a.
Proof.
 intros L J Y. unfold fits_weight. unfold gainAt in Y.
 replace (l^Z.of_nat a) with (l^Z.of_nat n*l^Z.of_nat (a-n)) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 replace (muL l^Z.of_nat n*(l^Z.of_nat n*l^Z.of_nat (a-n)*V)) with (l^Z.of_nat n*(muL l^Z.of_nat n*l^Z.of_nat (a-n)*V)) by ring.
 apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y].
Qed.
Theorem third_safe k h : (6<=k)%nat -> safeN k 1 h -> lin3e568_cut.thirdOK k h.
Proof. intros K S0. exact (fits_of (lamT 2) (threshold k 2) (thirdBase k) (h/2) h (lamT_ge 2) (half_le h) (safe_core k 1 h K S0)). Qed.
Theorem second_cut k h : (6<=k)%nat -> safeN k 0 h -> highN k 0 (S h) (S h/2) ->
 horizonX k=S h /\ (forall m,firstTest (secondD k) (initialUpper k) 1 m (horizonX k)) /\ lin3e786_switch.secondToll k=true /\ lin3e786_test.secondOK k=true.
Proof.
 intros K A B. pose proof (row_paid k 0 _ _ (S h) K (row_second k K) B) as P.
 pose proof (computed_second k K) as E. pose proof (proj1 (E h) (second_safe k h K A)) as G.
 assert (U:~(S h<horizonX k)%nat) by (intro T;exact (lin3e698_second.toll_over k (S h) K P (proj2 (E _) T))).
 assert (J:horizonX k=S h) by lia. split;[exact J|].
 assert (T:lin3e786_switch.secondToll k=true) by (unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;rewrite J;exact P).
 split;[rewrite J;intros m _;exact P|]. split;[exact T|].
 unfold lin3e786_test.secondOK. cbv zeta. rewrite T. reflexivity.
Qed.
Local Transparent horizonY limitAt.
Theorem third_cut k h : (6<=k)%nat -> (S h<thirdLength (horizonX k))%nat -> safeN k 1 h -> highN k 1 (S h) (S h/2) ->
 horizonY k=S h /\ extra k=false /\ tollL (PL k 3)<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k).
Proof.
 intros K M A B. pose proof (row_paid k 1 _ _ (S h) K (row_third k K) B) as T. change (dP (d4K k 0 0 0)) with (PL k 3) in T.
 destruct (computed_third k K) as (_ & L & Q).
 assert (Lo:(h<horizonY k)%nat) by (apply (proj1 (Q h ltac:(lia)));exact (third_safe k h K A)).
 assert (Up:~(S h<horizonY k)%nat).
 { intro J. pose proof (limit_spec (d4K k 0 0 0) (thirdValue k 0) (thirdLength (horizonX k))) as (_ & _ & Pr).
   fold (horizonY k) in Pr. specialize (Pr (S h) J). destruct (third_rapid k ltac:(lia)) as (_ & _ & _ & R1 & R2 & _).
   change (dP (d4K k 0 0 0)) with (PL k 3) in R1,R2. lia. }
 assert (E:horizonY k=S h) by lia. split;[exact E|]. rewrite E. split;[apply lin3f61_toll.extra_off;rewrite E;exact T|exact T].
Qed.
Local Opaque horizonY limitAt.
End lin3w11_rows.

Module lin3w11_tests.
Import lin3e27_geo lin3e39_inst lin3e92_inv lin3e83_law lin3e555_order lin3e309_factors lin3w11_mass lin3w11_rows lin3w48_pow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Opaque lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields
 lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge lamT
 lin3e549_second.basePrice Z.pow.
Lemma lam_step i : lamT (S i)=lamNext (lamT i). Proof. reflexivity. Qed.
Definition mxU (f:fl) : fl := if snd f=?0 then (Z.max 0 (4*fst f-3),0) else muU f.
Fixpoint lxU (i:nat) : fl := match i with O => upN (lam2,0) | S j => let f:=lxU j in let h:=mulU f (mxU f) in mulU h h end.
Lemma mxU_ok x f : UB x f -> UB (muL x) (mxU f).
Proof.
 intro H. unfold mxU. destruct (snd f=?0) eqn:E;[|apply muU_ok;exact H]. apply Z.eqb_eq in E.
 destruct H as ((A & B) & H). unfold val in H. rewrite E,Z.pow_0_r in H. unfold UB,okf,val. cbn [fst snd]. rewrite Z.pow_0_r. unfold muL. lia.
Qed.
Lemma lxU_ok i : UB (lamT i) (lxU i).
Proof.
 induction i as [|i IH];[apply UB_const;vm_compute;discriminate|]. pose proof (lamT_low i) as L. assert (L1:0<=lamT i) by lia.
 assert (M:0<=muL (lamT i)) by (unfold muL;lia).
 assert (P:0<=lamT i*muL (lamT i)) by (apply Z.mul_nonneg_nonneg;lia).
 pose proof (mulU_ok _ _ _ _ L1 M IH (mxU_ok _ _ IH)) as H.
 pose proof (mulU_ok _ _ _ _ P P H H) as H2. cbn [lxU]. cbv zeta.
 replace (lamT (S i)) with (lamT i*muL (lamT i)*(lamT i*muL (lamT i))) by (rewrite lam_step;unfold lamNext;ring). exact H2.
Qed.
Definition zpU (f:fl) (e:Z) : fl := match e with Zpos p => powU f p | _ => (1,0) end.
Definition zpD (f:fl) (e:Z) : fl := match e with Zpos p => powD f p | _ => (1,0) end.
Definition decD (f:fl) : fl := (Z.max 0 (fst f-1),snd f).
Fixpoint kU (k j:nat) : fl := match j with O => upN (KU k 0,0) | S i => mulU (mulU (1,34) (powU (lxU (S i)) 15)) (kU k i) end.
Fixpoint kL (k j:nat) : fl := match j with O => dnN (KL k 0,0) | S i => mulD (mulD (1022,24) (powD (lamD (S i)) 15)) (kL k i) end.
Definition topD (j:nat) (X:Z) : fl := mulD (mulD (decD (lamD (S j))) (1,36+16*Z.of_nat j)) (1,X).
Definition topU (j:nat) (X:Z) : fl := mulU (mulU (lxU (S j)) (1,36+16*Z.of_nat j)) (1,X).
Definition gU (j:nat) (U I:Z) : fl := mulU (zpU (mxU (lxU (S j))) I) (zpU (lxU (S j)) (U-I)).
Definition gD (j:nat) (U I:Z) : fl := mulD (zpD (muD (lamD (S j))) I) (zpD (lamD (S j)) (U-I)).
Definition leS (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(Z.min 2400 (snd g-snd f)) else (snd f-snd g<=?2400) && (fst f*2^(snd f-snd g)<=?fst g).
Definition safeT (k j:nat) (H X:Z) : bool := (0<=?X) && leS (mulU (4097,0) (mulU (gU j H (H/2)) (kU k j))) (mulD (1,10) (topD j X)).
Definition zeroT (k j:nat) (U X:Z) : bool := (0<=?X) && leS (mulU (1,12) (mulU (zpU (lxU (S j)) U) (kU k j))) (mulD (4095,3) (topD j X)).
Definition highT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (1,4) (topU j X)) (mulD (gD j U I) (kL k j)).
Lemma leS_leF f g : 0<=fst g -> leS f g=true -> leF f g=true.
Proof.
 unfold leS,leF. intros G. destruct (snd f<=?snd g) eqn:E;intro H.
 - apply Z.leb_le in E. apply Z.leb_le in H. apply Z.leb_le. refine (Z.le_trans _ _ _ H _).
   apply Z.mul_le_mono_nonneg_l;[exact G|]. apply Z.pow_le_mono_r;lia.
 - apply andb_prop in H. exact (proj2 H).
Qed.
Lemma leS_bounds a b f g : UB a f -> LB b g -> leS f g=true -> a<=b.
Proof. intros A B H. exact (le_bounds a b f g A B (leS_leF f g (proj1 (proj1 B)) H)). Qed.
Lemma one_ub : UB 1 (1,0). Proof. exact (UB_two 0 ltac:(lia)). Qed.
Lemma one_lb : LB 1 (1,0). Proof. exact (LB_two 0 ltac:(lia)). Qed.
Lemma zpU_ok x f e : 0<=x -> 0<=e -> UB x f -> UB (x^e) (zpU f e).
Proof. intros X0 E H. destruct e as [|p|p];cbn [zpU];[rewrite Z.pow_0_r;exact one_ub|apply powU_ok;assumption|lia]. Qed.
Lemma zpD_ok x f e : 0<=e -> LB x f -> LB (x^e) (zpD f e).
Proof. intros E H. destruct e as [|p|p];cbn [zpD];[rewrite Z.pow_0_r;exact one_lb|apply powD_ok;assumption|lia]. Qed.
Lemma decD_ok x f : 1<=x -> LB x f -> LB (x-1) (decD f).
Proof.
 intros X1 ((A & B) & H). unfold decD,LB,okf,val in *. cbn [fst snd]. split;[split;lia|].
 pose proof (Z.pow_pos_nonneg 2 (snd f) ltac:(lia) B) as P. destruct (Z.max_spec 0 (fst f-1)) as [[C ->]|[C ->]];nia.
Qed.
Lemma lit_ub c e : 0<=c -> 0<=e -> UB (c*2^e) (c,e). Proof. intros C E. split;[split;assumption|]. unfold val. cbn [fst snd]. lia. Qed.
Lemma lit_lb c e : 0<=c -> 0<=e -> LB (c*2^e) (c,e). Proof. intros C E. split;[split;assumption|]. unfold val. cbn [fst snd]. lia. Qed.
Lemma lam0 i : 0<=lamT i. Proof. pose proof (lamT_low i). lia. Qed.
Lemma mu0 i : 0<=muL (lamT i). Proof. pose proof (lamT_low i). unfold muL. lia. Qed.
Lemma pn x e : 0<=x -> 0<=x^e. Proof. apply Z.pow_nonneg. Qed.
Lemma kU_ok k j : (6<=k)%nat -> UB (KU k j) (kU k j).
Proof.
 intro K. pose proof (lin3w07_sharp.base_big k K) as W. induction j as [|j IH];[apply UB_const;exact (KU_nn k 0 ltac:(lia) W)|].
 cbn [kU KU]. assert (P:0<=lamT (S j)^15) by (apply pn;apply lam0).
 apply mulU_ok;[apply Z.mul_nonneg_nonneg;[apply p2n|exact P]|exact (KU_nn k j ltac:(lia) W)| |exact IH].
 apply mulU_ok;[apply p2n|exact P|apply UB_two;lia|]. exact (powU_ok _ _ 15 (lam0 _) (lxU_ok _)).
Qed.
Lemma KL0_nn k : (6<=k)%nat -> 0<=KL k 0.
Proof.
 intro K. cbn [KL]. unfold lin3h87_block.KLO2.
 assert (Y:0<lin3e83_law.Yq k 20 5) by (apply lin3e92_inv.Yq_pos;[lia|lia|unfold lin3e92_inv.expOK;lia]).
 apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|]. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|].
 apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia].
Qed.
Lemma kL_ok k j : (6<=k)%nat -> LB (KL k j) (kL k j).
Proof.
 intro K. induction j as [|j IH];[apply LB_const;exact (KL0_nn k K)|].
 cbn [kL KL]. apply mulD_ok;[|exact IH]. rewrite (Z.mul_comm (2^24) 1022).
 apply mulD_ok;[apply lit_lb;lia|]. exact (powD_ok _ _ 15 (lamD_ok _)).
Qed.
Lemma base_at k X : pK k=X -> base_power k=2^X. Proof. intros <-. reflexivity. Qed.
Lemma topD_ok k j X : 0<=X -> pK k=X -> LB (topN k j) (topD j X).
Proof.
 intros X0 E. unfold topN,topD,cR. rewrite (base_at k X E).
 apply mulD_ok;[|apply LB_two;exact X0]. apply mulD_ok;[apply decD_ok;[apply lamT_low|apply lamD_ok]|apply LB_two;lia].
Qed.
Lemma topU_ok k j X : 0<=X -> pK k=X -> UB (lamT (S j)*cR j*base_power k) (topU j X).
Proof.
 intros X0 E. unfold topU,cR. rewrite (base_at k X E). pose proof (lam0 (S j)) as L.
 apply mulU_ok;[apply Z.mul_nonneg_nonneg;[exact L|apply p2n]|apply p2n| |apply UB_two;exact X0].
 apply mulU_ok;[exact L|apply p2n|apply lxU_ok|apply UB_two;lia].
Qed.
Lemma gain_at l u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> gainAt l u i=muL l^I*l^(U-I).
Proof. intros L <- <-. unfold gainAt. rewrite Nat2Z.inj_sub by exact L. reflexivity. Qed.
Lemma gU_ok j u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> UB (gainAt (lamT (S j)) u i) (gU j U I).
Proof.
 intros L EU EI. rewrite (gain_at _ _ _ _ _ L EU EI). apply mulU_ok;[apply pn;apply mu0|apply pn;apply lam0| |].
 - apply zpU_ok;[apply mu0|lia|apply mxU_ok;apply lxU_ok].
 - apply zpU_ok;[apply lam0|lia|apply lxU_ok].
Qed.
Lemma gD_ok j u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> LB (gainAt (lamT (S j)) u i) (gD j U I).
Proof.
 intros L EU EI. rewrite (gain_at _ _ _ _ _ L EU EI). apply mulD_ok.
 - apply zpD_ok;[lia|apply muD_ok;[apply lamT_low|apply lamD_ok]].
 - apply zpD_ok;[lia|apply lamD_ok].
Qed.
Lemma gain0 j u i : 0<=gainAt (lamT (S j)) u i.
Proof. unfold gainAt. apply Z.mul_nonneg_nonneg;apply pn;[apply mu0|apply lam0]. Qed.
Theorem safe_test k j h H X : (6<=k)%nat -> pK k=X -> Z.of_nat h=H -> safeT k j H X=true -> safeN k j h.
Proof.
 intros K EX EH T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold safeN.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0.
 apply (leS_bounds _ _ _ _ (mulU_ok 4097 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ (gain0 _ _ _) K0) (lit_ub 4097 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ (gain0 _ _ _) K0 (gU_ok j h (h/2) H (H/2) (half_le h) EH ltac:(rewrite Nat2Z.inj_div,EH;reflexivity)) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (LB_two 10 ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
Theorem zero_test k j u U X : (6<=k)%nat -> pK k=X -> Z.of_nat u=U -> zeroT k j U X=true -> zeroN k j u.
Proof.
 intros K EX EH T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold zeroN. assert (U0:0<=U) by lia. rewrite EH.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (pn (lamT (S j)) U (lam0 _)) as L0.
 change 4096 with (2^12). replace (4095*(8*topN k j)) with (4095*2^3*topN k j) by (change (2^3) with 8;ring).
 apply (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 12) (Z.mul_nonneg_nonneg _ _ L0 K0) (UB_two 12 ltac:(lia))
   (mulU_ok _ _ _ _ L0 K0 (zpU_ok _ _ _ (lam0 _) U0 (lxU_ok _)) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 4095 3 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
Theorem high_test k j u i U I X : (6<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> highT k j U I X=true -> highN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold highN.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 4) N (UB_two 4 ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K)) T).
Qed.
End lin3w11_tests.

Module lin3w17_two.
Import lin3e40_l3 lin3e41_tow lin3e9_unit lin3e11_dom lin3e27_geo lin3e39_inst lin3e227_upper lin3e83_law lin3e437_six lin3e554_source lin3e786_switch
 lin3e786_test lin3e570_row lin3e659_bound lin3e653_start lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4
 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w11_tests lin3w48_pow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lam2 initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX
 horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA valueAt rowPrice rowFund lin3e729_caller.returnFields
 lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge lamT kapT lin3e549_second.basePrice
 base_power thirdBase KU KL unitR cR tollL Z.pow.
Theorem wide_full d r u : LvD d -> 0<=lin3e573_order.capital d r -> valueAt d r u (u/2)<=AP (dP d) -> wideMarker d r u=(u/2)%nat.
Proof.
 intros D B H. pose proof (half_le u) as U.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (Lw & [E|E] & _).
 - exact E.
 - exfalso. apply Z.leb_gt in E. fold (wideMarker d r u) in E,Lw.
   pose proof (lin3e573_order.mark_order d r u (wideMarker d r u) u (u/2) D B ltac:(lia) U (le_n _) Lw) as O. lia.
Qed.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent rowPrice cR base_power.
End lin3w17_two.

Module lin3w18_two.
Import lin3e39_sz lin3e40_l3 lin3e41_tow lin3e42_fast lin3e9_unit lin3e11_dom lin3e27_geo lin3e39_inst lin3e83_law lin3e437_six lin3e554_source
 lin3e20_zone lin3e786_switch lin3e786_test lin3e570_row lin3e659_bound lin3e653_start lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4
 lin3e305_room lin3e305_transfer lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w11_tests lin3w48_pow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lam2 initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX
 horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA wideMarker valueAt rowPrice rowFund
 lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge lamT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR lin3e227_upper.tollL Z.pow.
Lemma tiny_alg l x p kp : 2<=l -> 4<=x -> 0<=p -> 0<=kp<=l*x ->
 1024*(lin3e302_slope.spread l*((l-1)*(64*x-18*p-17)+10*kp))<=lamNext l*(2^16*x^4).
Proof.
 intros L X P K. pose proof (lin3e305_poly.spread_size l L) as [U V].
 assert (D:(l-1)*(64*x-18*p-17)+10*kp<=74*l*x) by nia.
 assert (A:lin3e302_slope.spread l*((l-1)*(64*x-18*p-17)+10*kp)<=32*l^3*(74*l*x)).
 { eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V]. }
 apply (Z.le_trans _ (l^4*(2424832*x))).
 - replace (l^4*(2424832*x)) with (1024*(32*l^3*(74*l*x))) by ring. clear - A L;lia.
 - apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;lia.
   + unfold lamNext. replace (l^4) with ((l*l)^2) by ring. apply Z.pow_le_mono_l;unfold muL;(clear - A D L U V X;nia).
   + lia.
   + change (2^16) with 65536. replace (x^4) with (x*(x*(x*x))) by ring.
     assert (B:16<=x*x) by (clear - A D L U X;nia). assert (C:64<=x*(x*x)) by nia. nia.
Qed.
Local Opaque kapLv.
Theorem kap_tiny k i : (6<=k)%nat -> 1024*kapT k (S i)<=row_scale k (S i).
Proof.
 intro K. pose proof (lin3i23_rows.all_constant k i K) as H. unfold row_scale in *.
 change (1024*kapLv (lamT i) (kapT k i) (PL k (S i))<=lamNext (lamT i)*4^Z.of_nat (Pnx (PL k (S i)))).
 rewrite lin3e305_transfer.quartic_size.
 pose proof (kapLv_form (lamT i) (kapT k i) (PL k (S i)) 0) as B.
 rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
 pose proof (cost_all _ (regA_PL k (S i) ltac:(lia))) as T.
 replace (0-4-CONL (PL k (S i))) with (64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17) by lia.
 pose proof (proj1 (regPL k (S i) ltac:(lia))) as Sz.
 assert (X4:4<=4^Z.of_nat (PL k (S i))) by (rewrite <-(Z.pow_1_r 4) at 1;apply Z.pow_le_mono_r;lia).
 apply tiny_alg;[apply lamT_ge|exact X4|apply Nat2Z.is_nonneg|exact (conj (kap_all k i ltac:(lia)) H)].
Qed.
Local Opaque kapT.
Definition over3N k j u i : Prop := 5*(lamT (S j)*cR j*base_power k)<=16*(gainAt (lamT (S j)) u i*KL k j).
Lemma over3_alg l x X kp : 2<=l -> 0<=X -> 1024*kp<=l*X -> 5*(l*X)<=16*((l-1)*x+kp) -> X<=4*x.
Proof. intros L X0 K H. assert (A:(l-1)*X<=(l-1)*(4*x)) by nia. apply Z.mul_le_mono_pos_l in A;lia. Qed.
Theorem row_over3 k j d r u i : (6<=k)%nat -> isRow k j d r -> (i<=u)%nat -> over3N k j u i -> 4^Z.of_nat (dP d)<=4*valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. pose proof (lamT_ge (S j)) as L.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i L) as G.
 assert (M:5*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=16*(gainAt (lamT (S j)) u i*massR k j)).
 { rewrite (size_unit k j). unfold over3N in H.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ 16 ltac:(lia) A)).
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ C (Z.eq_le_incl _ _ _)));ring. }
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (kap_tiny k j ltac:(lia)) as Kc.
 change (row_scale k (S j)) with (lamT (S j)*4^Z.of_nat (PL k (S (S j)))) in Kc.
 exact (over3_alg _ _ _ _ L (Z.pow_nonneg 4 _ ltac:(lia)) Kc M).
Qed.
Local Transparent rowPrice.
Definition over3T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (5,0) (topU j X)) (mulD (16,0) (mulD (gD j U I) (kL k j))).
Local Transparent cR base_power.
Theorem over3_test k j u i U I X : (6<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> over3T k j U I X=true -> over3N k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold over3N.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok 5 _ _ _ ltac:(lia) N (lit_ub 5 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok 16 _ _ _ (lit_lb 16 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
End lin3w18_two.

Module lin3w08_lean.
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3e40_l3 lin3e39_inst lin3e530_ledger lin3e27_geo lin3h22_values lin3e41_fin lin3e38_lvl
 lin3e38_sz lin3h36_four lin3i40_rows lin3i40_toll.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Opaque lin3h22_values.amountAt Z.pow.
Section Two.
Variable (k:nat).
Hypothesis (K:(7<=k)%nat).
Lemma regular_line : 16336*BL k=lin3e549_second.basePrice k.
Proof. exact (eq_sym (lin3h68_price.base_scale true k ltac:(clear - K;lia))). Qed.
End Two.
Import lin3w08_pow.
End lin3w08_lean.

Module lin3x12_line.
Import lin3e83_law Znumtheory Zpow_facts lin3e9_unit lin3e41_tow lin3h30_ladder lin3e39_inst lin3e27_geo lin3e302_pure lin3e38_lvl lin3h32_line
 lin3h36_four lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Import lin3w11_mass lin3w11_rows lin3w11_tests lin3w48_pow.
Lemma line_two k : (7<=k)%nat -> 16336*BL k=massR k 0.
Proof. intro K. exact (lin3w08_lean.regular_line k K). Qed.
Lemma line_three k : (7<=k)%nat -> 16336*TBL k=massR k 1.
Proof. intro K. exact (eq_sym (lin3h70_third.third_scaleL true k ltac:(lia))). Qed.
Lemma mass_step k i W V : 16336*W=massR k i -> V=factor (PL k (S (S i))) (lamT (S i))*(cfL (lamT (S i)) 4 1*W) -> 16336*V=massR k (S i).
Proof.
 intros H ->. cbn [massR]. unfold lin3e566_weight.childWeight. rewrite <-H,cf41. generalize (factor (PL k (S (S i))) (lamT (S i))) (muL (lamT (S i))) (lamT (S i)^3).
 clear. intros. ring.
Qed.
Lemma line_mass k j : (7<=k)%nat -> 16336*WG k j=massR k (S (S j)).
Proof.
 intro K. induction j as [|j IH].
 - apply (mass_step k 1 (TBL k) _ (line_three k K)).
   change (WG k 0) with (factor (PL k 3) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))). rewrite unit_three. reflexivity.
 - apply (mass_step k (S (S j)) (WG k j) _ IH).
   change (WG k (S j)) with (factor (dP (rowG k j)) (dlam (rowG k j))*(cfL (dlam (rowG k j)) 4 1*WG k j)).
   rewrite (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j),(row_size k j). reflexivity.
Qed.
End lin3x12_line.

Module lin3exv_rows.
(* The next row's marker 0 is about four times the value, for every level k and row j.  Coordinates: j = row - 2 (lin3w11_rows.isRow), the root row is lowD k 3.
   four_exact / root_four_exact: the exact identity on masses.  At t: the row at date 4t, marker 2t (its price at a date 0 mod 4); the root at date 4t-1, marker 2t (its extra marker (C+1)/2 at C = 3 mod 4);
   the next row at date t-3, marker 0. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist
 lin3e547_product lin3e549_second lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law.
Local Open Scope Z_scope.
Local Opaque lamT.
Lemma lam_S i : lamT (S i)=mm (lamT i)*mm (lamT i). Proof. exact (next_square (lamT i)). Qed.
Lemma size_S k i : 4^Z.of_nat (PL k (S i))=65536*(4^Z.of_nat (PL k i))^4. Proof. exact (lin3h78_sharp.pow_next (PL k i)). Qed.
Lemma kap_unit k i : (3<=k)%nat ->
 kapT k (S i)=Sp (lamT i)*((lamT i-1)*(64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17)+10*kapT k i).
Proof.
 intro K. pose proof (lin3e305_room.cost_all _ (lin3e42_fast.regA_PL k (S i) K)) as C.
 change (kapT k (S i)) with (kapLv (lamT i) (kapT k i) (PL k (S i))).
 pose proof (kapLv_form (lamT i) (kapT k i) (PL k (S i)) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B. unfold Sp,mm.
 replace (0-4-lin3e39_sz.CONL (PL k (S i))) with (64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17) by lia. reflexivity.
Qed.
Lemma cr_small k : (6<=k)%nat -> 0<=lin3e35_hcr.crK k<=4^Z.of_nat (lin3e35_kap.PK k)/16.
Proof.
 intro K. pose proof (lin3w07_sharp.base_big k K) as W. rewrite lin3e309_factors.base_four. unfold lin3e309_factors.base_power in *. unfold lin3e35_hcr.crK.
 replace (16*(2^pK k)^4) with ((2^pK k)^4*16) by ring. rewrite Z.div_mul by lia.
 assert (E:2^Z.of_nat (lin3e35_kap.PbK k)=2*2^pK k).
 { unfold lin3e35_kap.PbK,pK. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 assert (F:4^Z.of_nat k<=2^pK k).
 { change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|]. unfold pK,lin3e35_kap.P0K.
   pose proof (lin3e35_hcr.lK_Z k ltac:(lia)) as L. assert (Z.of_nat k<4^Z.of_nat k) by (apply Z.pow_gt_lin_r;lia). rewrite N_nat_Z. lia. }
 rewrite E. assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia). change (2^9) with 512 in W. set (w:=2^pK k) in *. clearbody w.
 replace (w^4) with (w*(w*(w*w))) by ring. assert (262144<=w*w) by nia. assert (w*262144<=w*(w*w)) by (apply Z.mul_le_mono_nonneg_l;lia). nia.
Qed.
Theorem kap_small k i : (6<=k)%nat -> 0<=kapT k i<=(lamT i-1)*(65*4^Z.of_nat (PL k i)).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (cr_small k K) as C. change (PL k 0) with (lin3e35_kap.PK k). change (kapT k 0) with (kap2K k). rewrite kap2K_G.
   pose proof (lin3e305_room.cost_all _ (lin3e42_fast.regA_PL k 0 ltac:(lia))) as Co. change (PL k 0) with (lin3e35_kap.PK k) in Co.
   pose proof (kapLv_form 256 (lin3e35_hcr.crK k) (lin3e35_kap.PK k) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
   pose proof (lin3e305_room.wide_size _ (proj1 (lin3e42_fast.regA_PL k 0 ltac:(lia)))) as Wd. change (PL k 0) with (lin3e35_kap.PK k) in Wd.
   change (lamT 0) with 68317413376. change ((4*256+1)*(256*muL 256+1)) with 267911425.
   pose proof (Z.mul_div_le (4^Z.of_nat (lin3e35_kap.PK k)) 16 ltac:(lia)). set (A:=4^Z.of_nat (lin3e35_kap.PK k)) in *. set (q:=A/16) in *. clearbody A q. lia.
 - rewrite (kap_unit k i ltac:(lia)),lam_S. set (l:=lamT i) in *. pose proof (lam_big i) as L. fold l in L. pose proof (sp_unit l) as U. pose proof (sp0 l L) as S0.
   pose proof (lin3e305_room.wide_size _ (proj1 (lin3e42_fast.regA_PL k (S i) ltac:(lia)))) as Wd.
   assert (Pp:1<=4^Z.of_nat (PL k i)) by (apply (Z.pow_le_mono_r 4 0);lia).
   assert (Pn:650*4^Z.of_nat (PL k i)<=4^Z.of_nat (PL k (S i))).
   { rewrite size_S. set (y:=4^Z.of_nat (PL k i)) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia. }
   set (X:=4^Z.of_nat (PL k (S i))) in *. set (Y:=4^Z.of_nat (PL k i)) in *. set (P:=Z.of_nat (PL k (S i))) in *. assert (P0:0<=P) by (unfold P;lia). clearbody X Y P l.
   change (2^20) with 1048576 in L.
   assert (Up:(l-1)*(64*X-18*P-17)+10*kapT k i<=(l-1)*(65*X)).
   { apply Z.le_trans with ((l-1)*(64*X)+10*((l-1)*(65*Y)));[|replace ((l-1)*(64*X)+10*((l-1)*(65*Y))) with ((l-1)*(64*X+650*Y)) by ring;apply Z.mul_le_mono_nonneg_l;lia].
     assert ((l-1)*(64*X-18*P-17)<=(l-1)*(64*X)) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
   split.
   + apply Z.mul_nonneg_nonneg;[lia|]. assert (0<=(l-1)*(64*X-18*P-17)) by (apply Z.mul_nonneg_nonneg;lia). lia.
   + rewrite <-U. replace (Sp l*(l-1)*(65*X)) with (Sp l*((l-1)*(65*X))) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem mm_small k i : (6<=k)%nat -> mm (lamT i)<=4^Z.of_nat (PL k i).
Proof.
 intro K. induction i as [|i IH].
 - apply Z.le_trans with (4^976);[vm_compute;discriminate|]. apply Z.pow_le_mono_r;[lia|]. pose proof (proj1 (regPL k 0 ltac:(lia))). lia.
 - rewrite size_S,lam_S. set (y:=4^Z.of_nat (PL k i)) in *. pose proof (lam_big i) as L. pose proof (proj1 (mm_big _ L)) as M. change (2^41) with 2199023255552 in M.
   set (m:=mm (lamT i)) in *. clearbody m y. assert (A:mm (m*m)<=4*((m*m)*(m*m))) by (unfold mm,muL;assert (0<=m*m) by nia;lia).
   assert (B:m*m<=y*y) by (apply Z.mul_le_mono_nonneg;lia). assert (C:(m*m)*(m*m)<=(y*y)*(y*y)) by (apply Z.mul_le_mono_nonneg;nia).
   replace (y^4) with ((y*y)*(y*y)) by ring. assert (0<=(y*y)*(y*y)) by nia. lia.
Qed.
Lemma gain_even l t : (0<l) -> gainAt l (4*t) (2*t)=mm l^Z.of_nat (2*t).
Proof. intro L. unfold gainAt,mm. replace (4*t-2*t)%nat with (2*t)%nat by lia. rewrite Z.pow_mul_l. ring. Qed.
Lemma gain_root l t : (1<=t)%nat -> l*gainAt l (4*t-1) (2*t)=mm l^Z.of_nat (2*t).
Proof.
 intro T. unfold gainAt,mm. replace (4*t-1-2*t)%nat with (2*t-1)%nat by lia. rewrite Z.pow_mul_l.
 replace (Z.of_nat (2*t)) with (Z.succ (Z.of_nat (2*t-1))) by lia. rewrite (Z.pow_succ_r l) by lia. ring.
Qed.
Lemma gain_base l h : gainAt l h 0=l^Z.of_nat h.
Proof. unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma power_split m t : (3<=t)%nat -> m^3*((m*m)^Z.of_nat (t-3)*m^3)=m^Z.of_nat (2*t).
Proof.
 intro T. replace (m*m) with (m^2) by ring. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma row_mass_at k j d r u i : isRow k j d r -> (i<=u)%nat ->
 (lamT (S j)-1)*valueAt d r u i+kapT k (S j)=gainAt (lamT (S j)) u i*massR k j.
Proof. intros (D & El & Ek & Ep & Em) I. pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. exact V. Qed.
Lemma root_mass_at k u i : (6<=k)%nat -> (i<=u)%nat ->
 (lamT 0-1)*valueAt (lowD k 3) (due k 0) u i+kapT k 0=gainAt (lamT 0) u i*startMass k.
Proof.
 intros K I. pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k K))) as D.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) u i D I) as V. rewrite lin3w13_rootg.cap_row,lin3w13_rootg.mass_row,lin3w13_rootg.lam_row in V. exact V.
Qed.
(* The exact identity, row j to row j+1 *)
Theorem four_exact k j d r d' r' t : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (3<=t)%nat ->
 let l:=lamT (S j) in let X:=4^Z.of_nat (dP d) in
 mm l^3*((lamT (S (S j))-1)*valueAt d' r' (t-3) 0+kapT k (S (S j)))=Sp l*Gr l X*((l-1)*valueAt d r (4*t) (2*t)+kapT k (S j)).
Proof.
 intros K R R' T l X. unfold l,X. clear l X. rewrite (row_mass_at k j d r (4*t)%nat (2*t)%nat R ltac:(lia)),(row_mass_at k (S j) d' r' (t-3)%nat 0%nat R' ltac:(lia)).
 destruct R as (_ & _ & _ & Ep & _). rewrite Ep. pose proof (lamT_ge (S j)) as L. rewrite gain_base,gain_even by lia. cbn [massR]. rewrite child_form,(lam_S (S j)).
 rewrite <-(power_split (mm (lamT (S j))) t T). ring.
Qed.
Lemma root_alg l N M B G0 x3 S G : l<>0 -> l*B=x3*(S*G*M) -> l*G0=x3*(N*x3) -> x3*(N*B)=S*G*(G0*M).
Proof.
 intros L EB EG. apply (Z.mul_reg_l _ _ l L). replace (l*(x3*(N*B))) with (x3*N*(l*B)) by ring. rewrite EB.
 replace (l*(S*G*(G0*M))) with (S*G*M*(l*G0)) by ring. rewrite EG. ring.
Qed.
Lemma base_child k : lamT 0*basePrice k=mm (lamT 0)^3*(Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (upperP k))*startMass k).
Proof.
 unfold basePrice. rewrite factor_form. change lam2 with (lamT 0). generalize (Sp (lamT 0)) (Gr (lamT 0) (4^Z.of_nat (upperP k))) (startMass k).
 unfold mm. generalize (muL (lamT 0)). generalize (lamT 0). clear. intros l u s g m. ring.
Qed.
Theorem root_four_exact k d' r' t : (6<=k)%nat -> isRow k 0 d' r' -> (3<=t)%nat ->
 let l:=lamT 0 in let X:=4^Z.of_nat (upperP k) in
 mm l^3*((lamT 1-1)*valueAt d' r' (t-3) 0+kapT k 1)=Sp l*Gr l X*((l-1)*valueAt (lowD k 3) (due k 0) (4*t-1) (2*t)+kapT k 0).
Proof.
 intros K R' T l X. unfold l,X. clear l X. rewrite (root_mass_at k (4*t-1)%nat (2*t)%nat K) by lia. rewrite (row_mass_at k 0 d' r' (t-3)%nat 0%nat R' ltac:(lia)).
 rewrite gain_base,(lam_S 0). pose proof (base_child k) as B. pose proof (gain_root (lamT 0) t ltac:(lia)) as G. rewrite <-(power_split (mm (lamT 0)) t T) in G.
 change (massR k 0) with (basePrice k). refine (root_alg (lamT 0) _ _ _ _ _ _ _ _ B G). pose proof (lamT_ge 0) as L. intro Z0. rewrite Z0 in L. apply L. reflexivity.
Qed.
End lin3exv_rows.
