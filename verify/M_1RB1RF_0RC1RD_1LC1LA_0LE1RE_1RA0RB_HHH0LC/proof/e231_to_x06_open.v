(* 29 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e101_to_e121_lev
 e106_to_e194_cut e115_to_e362_gate e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e184_to_e227_upper
 e196_to_e205_collision e197_bounds_to_dash e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e208_to_e371_end e210_to_e221_start
 e213_to_e220_choice e213_to_e221_partial e221_to_e613_wide e222_to_e364_carry e224_to_e483_uniform e225_return_to_start e225_to_e353_cells
 e226_to_e354_exit e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land
 e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e26_to_e485_digits e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e292_account_to_send e292_to_e624_price e30_to_e40_chk e354_to_e484_width e354_to_e490_anchor e362_to_e363_upper
 e365_to_e491_fund e36_to_e78_old e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e491_to_e706_join e492_to_e500_up
 e493_to_e497_balance e494_to_e499_train e495_to_e498_late e496_extra_to_relay e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e558_to_h89_step
 e610_to_h07_all e72_to_e76_stop e74_to_e196_spill e76_to_e121_irr e82_to_e90_run e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor
 e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3e214_rear lin3h07_width.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e231_exit.
Import lin3r_rules lin3e17_any lin3e213_contact lin3e216_room lin3e218_return lin3e221_loop lin3e224_guard lin3e224_cross lin3e225_short lin3e225_born
 lin3e225_path lin3e226_train lin3e226_descent lin3e226_space lin3e226_exit lin3e231_size lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stop_limit n d y A t c :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 upperOK ka d -> (Z.of_nat y<=120*p4 (depth n))%Z ->
 collisionData q (upperDebt ka d y) (upperMass ka d y) p A t c ->
 (Z.of_nat (3+t)<=256*p4 q+3)%Z.
Proof.
 intros ka q p H Y C.
 pose proof (counter_stop _ _ _ _ _ _ _ C) as T.
 pose proof (exit_scale n) as (_ & E & _). fold ka q p in E.
 pose proof (compare_p4 (depth n) q ltac:(unfold p,childP in E;lia)).
 pose proof (incoming_limit ka d y ltac:(unfold ka,level;lia) H ltac:(fold q;lia)) as Z0.
 fold q in Z0. lia.
Qed.
End lin3e231_exit.

Module lin3e231_rear.
Import lin3r_rules lin3b2_rle lin3e36_res lin3e20_zone lin3e36_resK lin3e115_entry lin3e216_room lin3e221_blocks lin3e221_place lin3e221_full
 lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e225_contact lin3e224_rear lin3e226_train lin3e226_space lin3e227_relay lin3e227_cycle
 lin3e227_above lin3e25_body lin3e226_exit lin3e227_start lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma saved_exact n y b r : Fin r ->
 exists Rt, tailAt n b r=den Rt 0inf /\ savedRear y (lin3e197_span.behind (exitSize n) b r) =
    denZ (upperP (level n)) (zStart (level n) y) Rt.
Proof.
 intro R. assert (H:Fin (tailAt n b r)).
 { unfold tailAt,lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (Rt & E). exists Rt. split;[exact E|].
 change (savedRear y (lin3e197_span.behind (exitSize n) b r) = denZ (upperP (level n)) [([N.of_nat (y-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id.
 unfold savedRear,tailAt in *. rewrite E. reflexivity.
Qed.
Theorem start_exact n N k i t nn l b y r u x :
 let ka:=level n in let a:=basePair ka k in let j:=nextEight i in let d:=twoExtra t in
 let left:=highLeft (pending ka N k l) (blocks ka (i+6) d) (bigToken u x) in
 i0K ka+3<=2*k -> i+8=2*k+1 -> 2*fourMore k<=N -> fitsK ka nn -> a+10<=nn ->
 gates ka i t -> gates ka j d -> carryData ka i t u x ->
 (p4 (exitSize n)<=Z.of_nat y)%Z -> Fin r ->
 exists Rt mid dst w, tailAt n b r=den Rt 0inf /\
 PairInv n N (S k) (S d) (Placed w) l (denZ (upperP ka) (zStart ka y) Rt) mid /\
 stackExit n left y b r -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) i t l (denZ (upperP ka) (zStart ka y) Rt) dst.
Proof.
 intros ka a j d left I L J F A H T C Y R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (E1:i4K ka a=i+6) by (unfold a,i4K,basePair;lia).
 assert (E2:i6K ka a=j) by (unfold a,i6K,basePair,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka a) d).
 { apply less_floor.
   pose proof (proj1 (proj2 (proj2 (proj2 H)))) as M.
   replace (i+6) with (i6K ka (a-2)) in M by (unfold a,i6K,basePair;lia).
   pose proof (floor_out ka nn (a-2) d K F ltac:(lia) M) as V.
   replace (i6K ka (a-2)) with (i4K ka a) in V by (unfold i6K,i4K,a,basePair;lia). exact V. }
 pose proof (proj1 (carry_data _ _ _ _ _ K H C)) as U.
 assert (G:3<=y).
 { pose proof (compare_p4 1 (exitSize n) ltac:(unfold exitSize,trainExit;lia)) as P.
   change (4<=p4 (exitSize n))%Z in P. lia. }
 assert (M:gates ka (i6K ka a) d) by (rewrite E2;exact T).
 destruct (reenter_cycle n N k nn d (bigToken u x) y l
   (lin3e197_span.behind (exitSize n) b r) ltac:(fold ka;lia) J F A E3 M U G)
   as (_ & mid & s & m & Inv & D & P & Q).
 fold ka a in Inv,D,P,Q. rewrite E1 in P. rewrite E2 in D,Inv,Q.
 destruct (saved_exact n y b r R) as (Rt & S0a & Z0). fold ka in Z0.
 rewrite Z0 in Inv,Q.
 exists Rt,mid. eexists. exists (lowerGap ka j d (bigToken u x)).
 split;[exact S0a|]. split;[exact Inv|]. split;[exact P|]. split;[exact Q|].
 unfold Relay. cbv zeta. fold ka d j.
 split;[unfold fourMore;lia|]. split;[exact J|]. split;[unfold fourMore;lia|].
 split;[exact H|]. split;[exact T|]. exists u,x,s,m. exact (conj C (conj D eq_refl)).
Qed.
End lin3e231_rear.

Module lin3e234_paid.
Import lin3b2_rle lin3e82_tok lin3e213_train lin3e202_blank lin3e221_start lin3e227_relay lin3e227_first lin3e228_free lin3e228_loop lin3e228_two
 lin3e229_window lin3e229_facts lin3e229_trails lin3e228_five lin3e229_five lin3e230_loop lin3e232_guards lin3e231_known lin3e232_contact
 lin3e233_pass lin3e227_start lin3e233_five lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid3 n := Z.to_nat (p4 (span3 n)).
Lemma paid3_eq n : Z.of_nat (paid3 n)=p4 (span3 n).
Proof. unfold paid3. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos (span3 n));lia]. Qed.
Definition far3 n b r := [S0]^^(b-paid3 n) *> r.
Lemma split_tail n b r Rt :
 tailAt n b r=den Rt 0inf -> (p4 (span3 n)<=Z.of_nat b)%Z ->
 tailAt n (paid3 n) (far3 n b r)=den Rt 0inf.
Proof.
 intros E B. rewrite <- E. unfold tailAt,lin3e197_span.behind,far3.
 rewrite <- zsplit. replace (paid3 n+(b-paid3 n)) with b by (pose proof (paid3_eq n);lia).
 reflexivity.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth
 lin3e137_cnt.cntA lin3e78_old.chk lin3e227_upper.UpInv zStart lin3e227_upper.zone lin3e20_zone.denZ Relay lin3e221_loop.PairInv
 lin3e225_contact.highLeft lin3e226_space.exitSize advance twoTurns Aligned lin3e224_guard.upperOK lin3e224_class.balanced lin3e92_inv.remT highLast
 lin3e229_test.passesU fits lin3e230_tight.funded lin3e232_short.tooShort lin3e232_high.smallWindow span3.
End lin3e234_paid.

Module lin3e234_down.
Import lin3r_rules lin3r_round lin3t_round lin3e82_word lin3e190_merge lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e9_inv lin3m2_ahalf
 lin3e221_loop lin3e233_train lin3e230_fire lin3e234_scale lin3e234_paid lin3e234_fall lin3e233_pass lin3e233_end lin3e233_middle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition evenValue n I b :=
 let q:=third (level n) in let p:=span3 n in
 (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room3 n I b W Z v :
 let q:=third (level n) in let p:=span3 n in
 let f:=even3 n in let V:=evenValue n I b in let g:=N.to_nat Z+(b-paid3 n) in
 middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paid3 n)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros q p f V g M H (X & L & _ & E).
 pose proof (proj2 (train_scale n)) as A. fold p q in A.
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid3 n)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paid3_eq n) as U. fold p in U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold evenValue in V. fold q p z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition evenRemain n I b :=
 Z.to_nat (base (even3 n)-evenValue n I b-Z.of_nat (cOv (even3 n))).
Theorem down3 n I b W Z v :
 let q:=third (level n) in let p:=span3 n in let f:=even3 n in
 let V:=evenValue n I b in let g:=N.to_nat Z+(b-paid3 n) in
 let B:=full KE [] W v g in let t:=evenRemain n I b in
 middle q I -> (16*p4 f<=Z.of_nat b)%Z -> Rep (after3 q p I (paid3 n)) W Z ->
 forall l Bs r, exists a, (2<=a)%N /\ (8*p4 f<=Z.of_nat t)%Z /\
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] f tE)%Z /\
 cfgS (after3 q p I (paid3 n)) W (ls l (btoks Bs)) v ([S0]^^(N.to_nat Z) *> far3 n b r)
 -[tm]->+ overflow3 l Bs f a t r.
Proof.
 intros q p f V g B t M H R l Bs r.
 destruct (room3 n I b W Z v M H R) as (D & A). fold f V g B in D,A.
 destruct (discard KE [] f V B W v g (ls l (btoks Bs)) r ltac:(discriminate) D)
  as (s & m & h & _ & J & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B J Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - unfold t,evenRemain. fold f V. lia.
 - split;[exact X|]. unfold far3. rewrite <-zsplit.
   exact (evstep_progress_trans _ _ _ _ Run (T l Bs r)).
Qed.
End lin3e234_down.

Module lin3e248_decrease.
Import lin3d25_comp lin3d27_death lin3e38_lvk lin3e224_cross lin3e230_fire lin3e213_contact lin3e213_train lin3e218_limit lin3e218_zero
 lin3e218_return lin3e218_pair lin3e219_value lin3e203_parent lin3e221_partial lin3e221_loop lin3e225_five lin3e225_path lin3e225_resume
 lin3e226_train lin3e226_descent lin3e226_space lin3e233_middle lin3e233_train lin3e233_pass lin3e234_scale lin3e234_down lin3e136_gap lin3e203_ret
 lin3e201_apply lin3e93_sweep.
Local Open Scope nat_scope.
Lemma first_spend q V g : (0<=V)%Z -> remains q V g<=g.
Proof.
 intro H. pose proof (four_pos (S q)). unfold remains,gdead. lia.
Qed.
Lemma second_spend n nn a v g h : ready_pair n nn a v g h ->
 lin3e225_five.backGap n a v g h<=h.
Proof.
 intros (F & J & G & B & _).
 set (ka:=S (S n)+2) in *.
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G B) as (rho & k & H & _).
 pose proof (strong_credit ka a v rho k (sizeV (t0 n)) g K H) as M.
 change (4*p4 (depth n)<=credit (depth n) (outputV n a v g))%Z in M.
 pose proof (base_range (width0 (depth n))). pose proof (four_pos (depth n)).
 unfold lin3e225_five.backGap,residue0,free0. lia.
Qed.
Lemma child_spend q c : (0<=chargeChild q c)%Z.
Proof.
 unfold chargeChild. pose proof (lin3d27_death.Kd_nonneg q).
 assert (U:(0<=lin3d25_comp.Uout q)%Z)
    by (apply lin3d18_frame.UO_nonneg;[right;reflexivity|lia]). lia.
Qed.
Lemma exit_spend n D :
 let q:=qHigh (level n) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 (0<=exitCost (exitSize n) (trainResult q (childP n) (value q D)))%Z.
Proof.
 intros q H. pose proof (train_floor _ _ _ (parent_range n D H)) as R.
 fold q in R. pose proof (four_pos (S (exitSize n))). unfold exitCost. lia.
Qed.
Lemma third_spend n I b :
 lin3e233_middle.middle (third (level n)) I -> evenRemain n I b<=b.
Proof.
 intro M. pose proof (proj2 (train_scale n)) as F.
 pose proof (proj2 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 (third (level n)) (span3 n)) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z,z3;destruct F;lia)) as J.
 rewrite <-p4_eq in J. pose proof (base_range (even3 n)).
 cbv zeta in A. unfold evenRemain,evenValue. cbv zeta. fold z. assert (2<=z) by (unfold z,z3;lia). lia.
Qed.
Lemma spent (h rear x gap b:nat) (c e:Z) :
 h<=rear -> x<=h -> (0<=c)%Z -> (0<=e)%Z -> (Z.of_nat gap=Z.of_nat x-c)%Z ->
 (Z.of_nat b=Z.of_nat gap-e)%Z -> b<=rear.
Proof. lia. Qed.
End lin3e248_decrease.

Module lin3e348_mod.
Import lin3e27_law lin3e213_train lin3e39_sz lin3e42_fast lin3e237_value lin3e257_div lin3e274_return lin3e292_choose lin3e292_price lin3e292_send
 lin3e238_poly lin3e93_sweep.
Local Open Scope Z_scope.
Lemma price_four P x g : price3 P x g=15*(price3 P x g / 15) /\ (price3 P x g/15) mod 4=3.
Proof.
 destruct (divisors P) as (b & c & E & _).
 assert (D:price3 P x g=15*(price3 P x g / 15)).
 { unfold price3. rewrite E. lia. }
 split;[exact D|].
 unfold price3 in *. unfold CD in *. fold (pc3 P) in *. rewrite !third_ff in *.
 rewrite Z.pow_2_r in D |- *. clear E. lia.
Qed.
Lemma bill_four P x g : RegA P -> (bill P x g/15) mod 4=0.
Proof.
 intros [R [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P R D).
 assert (F:final3 P=4) by exact (uEcQ_R P R D).
 destruct (price_four P x g).
 unfold bill. lia.
Qed.
Lemma read_four P x g G :
 Z.of_N G mod 4=0 -> reading P x g G mod 4=0 /\ choice P x g G=false.
Proof.
 intro H.
 assert (E:reading P x g G mod 4=0).
 { unfold reading. rewrite fourS. pose proof (proj2 (price_four P x g)). lia. }
 split;[exact E|]. unfold choice,parity,bres.
 replace ((-reading P x g G) mod 4) with 0 by lia. reflexivity.
Qed.
Lemma weight_four P x g G :
 RegA P -> 0<=x -> Z.of_N G mod 4=0 -> token P x g mod 4=1 ->
 Z.of_nat (weight P x g G) mod 4=1.
Proof.
 intros R X M T.
 pose proof (yield_floor P x g R X).
 pose proof (proj1 (exact_fees P x g)).
 destruct (price_four P x g). unfold weight. lia.
Qed.
End lin3e348_mod.

Module lin3e340_fee.
Import lin3b1_jump lin3e9_unit lin3e27_merge lin3e27_law lin3e237_value lin3e238_poly lin3e38_sz lin3e39_sz lin3e42_fast lin3e229_hit lin3e257_div.
Local Open Scope Z_scope.
Definition debt a p b c x := 32*a + 128*a*(x-b) - 23*p - 50 - b - 4*c.
Definition net a p l e b c x :=
 let f:=1024*(a*a) in let h:=debt a p b c x in
 22*f^2 - 120*(2*p+6)*(f+1) - 127 - 30*f*h +
 15*(x + (8*l+11*p+42) - 3 + (128*a*x+e-h)) +
 5*(2*f+12*(2*p+3)+55).
Lemma fee_form P b c x g :
 RegSz P -> Z.of_N g=hitCost P b c ->
 15*(token P x g-6)=net (4^Z.of_nat P) (Z.of_nat P) (Z.of_N (LpN P))
     (PEc (S P) (KR P) true) b c x.
Proof.
 intros R Eq. rewrite (proj1 (exact_fees P x g)).
 pose proof (hit_closed P b c x R) as H.
 unfold hitValue,hitY in H.
 assert (U:hitCost P b c-4=128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
     debt (4^Z.of_nat P) (Z.of_nat P) b c x).
 { unfold debt. nia. }
 unfold yield3,price3. rewrite Eq,U.
 pose proof (OGPE_R _ R) as G. assert (O:OGc (S P) (KR P) true = 8*Z.of_N (LpN P)+11*Z.of_nat P+42+PEc (S P) (KR P) true) by lia. rewrite O.
 unfold CD. fold (pc3 P). rewrite third_ff.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) by (unfold pc3;lia).
 unfold net. ring.
Qed.
Lemma fee_mod a p l e b c x t :
 p mod 4=0 -> e mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 15*(t-6)=net a p l e b c x -> (t-2) mod 4=3.
Proof. unfold net,debt. intros. lia. Qed.
Lemma charge_mod P : RegA P -> PEc (S P) (KR P) true mod 4=0.
Proof. intro R. rewrite <- (PEf_eq P R). unfold PEf. lia. Qed.
End lin3e340_fee.

Module lin3e351_fee.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e42_fast lin3e38_lvl lin3e245_fire lin3e236_deposit lin3e229_hit lin3e223_place lin3e9_inv lin3e348_mod
 lin3e252_value lin3e257_div lin3e39_inst lin3e190_merge lin3e239_cells lin3e245_test lin3e340_fee lin3e271_full lin3e237_value lin3e16_child
 lin3e40_l3 lin3e245_last.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition row_res ka := forall z, z mod mZ (ka+7)=c3h ka -> z mod 4=3.
Lemma third_one ka b c x :
 let P:=front3 ka in
 (3<=ka)%nat -> row_res ka -> bounded3 ka b -> bounded3 ka c -> bounded3 ka x ->
 token P x (train_cost P b c) mod 4=1.
Proof.
 intros P K M B C X.
 assert (R:RegA P) by exact (regA_PL ka 2 K).
 pose proof (priced3 ka b c K (proj1 (proj2 B)) (proj1 (proj2 C))) as U.
 change (Z.of_N (train_cost P b c)=hitCost P b c) in U.
 pose proof (fee_form _ _ _ x _ (proj1 R) U) as F.
 assert (A:Z.of_nat P mod 4=0) by (change (Z.of_nat (PL ka 2) mod 4=0);destruct (PL_mod4 ka 1);lia).
 pose proof (fee_mod _ _ _ _ _ _ _ _ A (charge_mod P R) (M _ (proj1 B)) (M _ (proj1 X)) F).
 lia.
Qed.
Lemma mass_one ka x g rho m s inc G :
 let P:=front3 ka in let q:=fourthSize ka in
 measured4 ka x g rho m s inc -> token P x g mod 4=1 ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G)) mod 4=(Z.of_N G+1) mod 4.
Proof.
 intros P q M T.
 pose proof (proj1 (measured_data4 _ _ _ _ _ _ _ M)) as Y.
 destruct M as ((_ & _ & J & _) & _).
 change (15*psi (FO q tE) s=price3 P x g) in J.
 rewrite psiO_cells in J. unfold token in T.
 unfold deposit,bigToken in Y. fold P in Y.
 pose proof (proj2 (price_four P x g)).
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
End lin3e351_fee.

Module lin3e352_sum.
Import lin3b1_jump lin3e236_deposit lin3e238_cross lin3e239_band lin3e42_fast lin3e98_frz0 lin3e107_cfold lin3e242_fall lin3e136_gap lin3e239_edge
 lin3e38_lvl lin3e351_fee lin3e238_guard lin3e39_inst lin3e39_sz.
Local Open Scope Z_scope.
Lemma joined_price q p D B g :
 (Nfz p<=g)%nat ->
 (credit4 q p D B+rest4 q p D g) mod 4 =
 (Z.of_nat B+Z.of_nat g-Z.of_nat (Nfz p)+2) mod 4.
Proof.
 intro G. pose proof (frz_room0 p) as H.
 unfold credit4,rest4,gdead,fzBL. rewrite !length_app,flat_len,!lpow_length.
 cbn [rl rtl length] in H |- *. lia.
Qed.
Lemma incoming_price ka r h :
 (3<=ka)%nat -> row_res ka -> allows3 ka r ->
 Z.of_nat (mass4 ka r h) mod 4=(Z.of_nat h+2) mod 4.
Proof.
 intros K Res R.
 pose proof (Res _ (proj1 (proj1 R))) as M.
 pose proof (proj1 (allows_range _ _ R)) as U.
 set (P:=front3 ka).
 assert (A:RegA P) by exact (regA_PL ka 2 K).
 assert (Z0:Z.of_nat P mod 4=0) by
    (change (Z.of_nat (PL ka 2) mod 4=0);destruct (PL_mod4 ka 1);lia).
 pose proof (OGPE_R P (proj1 A)).
 unfold mass4. fold P. rewrite Z2Nat.id by lia. lia.
Qed.
Theorem sum_price ka p r h g D :
 (3<=ka)%nat -> row_res ka -> allows3 ka r -> (Nfz p<=g)%nat ->
 (credit4 (even4 ka) p D (mass4 ka r h)+rest4 (even4 ka) p D g) mod 4=
 (Z.of_nat h+Z.of_nat g-Z.of_nat (Nfz p)) mod 4.
Proof.
 intros K M R G. rewrite joined_price by exact G.
 pose proof (incoming_price _ _ h K M R). lia.
Qed.
End lin3e352_sum.

Module lin3e353_low.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_inv lin3e38_k2 lin3e223_place lin3e229_facts lin3e230_fire lin3e236_measure lin3e236_deposit
 lin3e42_fast lin3e348_mod lin3e257_div lin3e237_value lin3e38_lvl lin3e340_fee lin3e239_cells lin3e271_full lin3e16_child lin3e190_merge
 lin3e229_test lin3e229_hit lin3e39_inst.
Local Open Scope Z_scope.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL psi lin3e38_up.newLv lin3e224_cross.bigSix
 lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Definition low_res ka := forall z, z mod mZ (ka+5)=c2K ka -> z mod 4=3.
Lemma low_one ka b c x :
 let P:=upperP ka in
 (3<=ka)%nat -> low_res ka -> boundedU ka b -> boundedU ka c -> boundedU ka x ->
 token P x (train_cost P b c) mod 4=1.
Proof.
 intros P K M B C X.
 assert (R:RegA P) by exact (regA_PL ka 1 K).
 pose proof (priced_gap ka b c K (proj1 (proj2 B)) (proj1 (proj2 C))) as U.
 change (Z.of_N (train_cost P b c)=hitCost P b c) in U.
 pose proof (fee_form _ _ _ x _ (proj1 R) U) as F.
 assert (A:Z.of_nat P mod 4=0) by (change (Z.of_nat (PL ka 1) mod 4=0);destruct (PL_mod4 ka 0);lia).
 pose proof (fee_mod _ _ _ _ _ _ _ _ A (charge_mod P R) (M _ (proj1 B)) (M _ (proj1 X)) F).
 lia.
Qed.
Lemma low_mass ka x g rho m s inc G :
 let P:=upperP ka in let q:=third ka in
 measured ka x g rho m s inc -> token P x g mod 4=1 ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G)) mod 4=(Z.of_N G+1) mod 4.
Proof.
 intros P q M T.
 pose proof (proj1 (measured_data _ _ _ _ _ _ _ M)) as Y.
 destruct M as ((_ & _ & J & _) & _).
 change (15*psi (FO q tE) s=price3 P x g) in J.
 rewrite psiO_cells in J. unfold token in T.
 unfold deposit,bigToken in Y. fold P in Y.
 pose proof (proj2 (price_four P x g)).
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
End lin3e353_low.

Module lin3e353_cancel.
Import lin3t_round lin3e213_contact lin3e98_frz0 lin3e107_cfold lin3e234_down lin3e234_scale lin3e236_deposit lin3e233_pass lin3e16_child lin3m2_ahalf
 lin3k_phi lin3e351_mass lin3e353_cells lin3d31_orbit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma cancel_cells p : 1<=p ->
 (lin3e213_contact.base (S p)+lin3e190_merge.bias [] (S p) tE
  -Z.of_nat (cOv (S p))-Z.of_nat (Nfz p)=
   -(8*Z.of_nat (Lp p)+4*Z.of_nat p+20))%Z.
Proof.
 intro H. unfold lin3e213_contact.base,evenF. rewrite psiE_cells.
 unfold cE. rewrite <-lin3d31_orbit.phiE_N. cbn [N.to_nat].
 pose proof (whole_cells p H). lia.
Qed.
Theorem overflow_sum n I b a B :
 let q:=even3 n in let p:=depositSize n in let g:=evenRemain n I b in
 (0<Z.of_nat g)%Z ->
 (Z.of_N a=5+Z.of_nat (B+olen1 (lastObj (span3 n) b))+evenValue n I b+
   lin3e190_merge.bias [] q tE)%Z ->
 ((Z.of_N a+Z.of_nat g-Z.of_nat (Nfz p)) mod 4=(Z.of_nat B+Z.of_nat b) mod 4)%Z.
Proof.
 intros q p g G E.
 assert (P:1<=p) by (unfold p,depositSize;lia).
 pose proof (cancel_cells _ P) as C.
 assert (Q:q=S p) by exact (proj2 (proj2 (deposit_scale n))).
 rewrite <- Q in C. unfold g,evenRemain in G |- *. fold q in G |- *.
 pose proof (object_mod (span3 n) b) as T.
 rewrite Nat2Z.inj_add in E. lia.
Qed.
End lin3e353_cancel.

Module lin3e354_return.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e17_any lin3s7_blk lin3e190_merge lin3e213_contact lin3d31_child lin3d25_comp lin3d27_death
 lin3e79_room lin3e225_born lin3e197_dash lin3d0_closure lin3e225_resume lin3e82_word lin3e136_gap lin3e354_saved lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem returned_width q d B p A t c G :
 2<=p -> (0<value q d)%Z -> collisionData q d B p A t c ->
 (10*Z.of_N (LpN p)<=Z.of_nat G)%Z ->
 exists W g, length W=S q /\ (Ew W=4*value q d+4)%Z /\
 Z.of_nat g=(Z.of_nat G-chargeChild p c)%Z /\
 3+t+rl (enc (2::dg W))=B+6 /\
 forall l r, childAt p A t (G-c) l r -[tm]->+ afterReturn p l t W g r.
Proof.
 intros P V (X & h & b & L & Stop & _ & C & T & -> & F) H.
 destruct (saved_cells _ _ _ _ _ _ _ _ Stop V T) as (W & Len & Val & Cells & Eq).
 pose proof (LpN_pos p). pose proof (KdU_bnd p ltac:(lia)) as K.
 assert (D:(Kd p<=Z.of_nat (G-c)-Uout p)%Z) by lia.
 exists W,(Z.to_nat (Z.of_nat G-chargeChild p c)). split;[exact Len|].
 split;[exact Val|]. split;[unfold chargeChild;lia|].
 split.
 { destruct Stop as (_ & LX & _ & _ & Full & _).
   unfold full in Full. rewrite cl_P in Full by (discriminate || reflexivity).
   cbn [hc tlen kT tc length] in Full.
   change (3+t+(5+rl (enc (dg W)))=B+6). rewrite rl_dg,Len. lia. }
 intros l r.
 destruct (child_resume p l _ (3+t) (G-c) r P F D) as (g & E & Run).
 rewrite Eq,restore,all_train in Run.
 replace (S (p-1)) with p in Run by lia.
 replace (Z.to_nat (Z.of_nat G-chargeChild p c)) with g by
  (pose proof (LpN_pos p);unfold chargeChild;lia).
 unfold afterReturn,childAt. rewrite Eq. exact Run.
Qed.
End lin3e354_return.

Module lin3e354_rear.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_sz lin3e223_place lin3e224_guard lin3e225_short lin3e196_born lin3e225_resume
 lin3e353_cancel lin3e218_return lin3e218_zero lin3e218_limit lin3e354_birth lin3e353_low lin3e38_fin lin3e38_lvl lin3e39_inst lin3e39_sz.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma after_fee z V h c g :
 let p:=S z in let b:=residue0 z V h in
 birth_cost p c -> 0<b -> Z.of_nat g=(Z.of_nat b-chargeChild p c)%Z ->
 (Z.of_nat g mod 4=Z.of_nat h mod 4)%Z.
Proof.
 intros p b C B G.
 rewrite (child_fee_exact p c ltac:(unfold p;lia) C) in G.
 pose proof (cancel_cells p ltac:(unfold p;lia)) as E.
 assert (A:(lin3e190_merge.bias [] (S p) tE= -4*Z.of_nat (S p)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold b,residue0,free0 in B,G. change (width0 z) with (S p) in B,G.
 unfold lin3e218_limit.credit in B,G. lia.
Qed.
Lemma incoming_mod ka d y :
 (3<=ka)%nat -> low_res ka -> upperOK ka d ->
 (Z.of_nat (upperMass ka d y) mod 4=(Z.of_nat y+2) mod 4)%Z.
Proof.
 intros K R H. pose proof (R _ (proj1 H)) as M.
 assert (A:(0<=d)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 (proj2 H))).
 pose proof (OGPE_R _ (regP2 ka K)) as O. fold (upperP ka) in O.
 assert (D:(Z.of_nat (upperP ka) mod 4=0)%Z) by
  (change (Z.of_nat (PL ka 1) mod 4=0)%Z;destruct (PL_mod4 ka 0);lia).
 unfold upperMass. cbv zeta. rewrite Z2Nat.id by lia. lia.
Qed.
End lin3e354_rear.

Module lin3e354_sum.
Import lin3k_phi lin3b1_jump lin3e213_train lin3e221_loop lin3e224_guard lin3e224_cross lin3e225_short lin3e225_born lin3d0_closure lin3e225_resume
 lin3e225_path lin3e225_five lin3e218_return lin3e354_rear lin3e353_low lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem opening_sum n a d y v g h D A t c W r u b :
 let ka:=level n in let p:=childP n in let B:=upperMass ka d y in
 let G:=backGap n a v g h in
 low_res ka -> upperOK ka d -> (196*p4 (depth n)<=Z.of_nat G)%Z ->
 collisionData (qHigh ka) D B p A t c ->
 Z.of_nat r=(Z.of_nat G-chargeChild p c)%Z ->
 3+t+rl (enc (2::dg W))=B+6 ->
 ((Z.of_nat u+Z.of_nat b) mod 4=(Z.of_nat (3+t+rl (enc (2%nat::dg W)))+Z.of_nat r) mod 4)%Z ->
 ((Z.of_nat u+Z.of_nat b) mod 4=(Z.of_nat y+Z.of_nat h) mod 4)%Z.
Proof.
 intros ka p B G Res OK High (_ & _ & _ & _ & _ & Born & _) Fee Width Sum.
 pose proof (incoming_mod ka d y ltac:(unfold ka,level;lia) Res OK) as Mass. fold B in Mass.
 assert (Pos:0<G) by (pose proof (four_pos (depth n));lia).
 pose proof (after_fee (depth n) (outputV n a v g) h c r Born Pos Fee) as Gap.
 rewrite Width in Sum. clear - Sum Mass Gap. lia.
Qed.
End lin3e354_sum.

Module lin3e370_prime.
Import lin3r_rules lin3e36_res lin3e36_resK lin3e213_pair lin3e137_cnt lin3e222_child lin3e221_place lin3e221_loop lin3e223_place lin3e223_token
 lin3e223_lower lin3e223_return lin3e223_cycle lin3e224_rear lin3e227_relay lin3e368_origin lin3e369_cycle lin3e369_relay lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition remainderAt ka i t w s := upperRemainder ka s (cycleRear ka i t w).
End lin3e370_prime.

Module lin3i26_tests.
Import lin3e35_kap lin3e83_law lin3e223_place lin3e224_class lin3e224_margin lin3e221_next lin3e228_loop lin3e492_quick lin3e495_res lin3e498_short
 lin3e498_num lin3e498_cross.
Local Open Scope nat_scope.
Definition openH ka := if ka =? 15 then ka+8 else ka+9.
Definition openTest ka :=
 (next_test_at ka 9 2 6 && next_test_at ka 17 4 6 &&
 (let '(a,b):=high_test ka 9 0 (openH ka) in a && b) && (upper_res ka 9 0 1 =? 3)%Z)%bool.
Lemma open_tests ka : 8<=ka<=17 ->
 next_test_at ka 9 2 6=true /\ next_test_at ka 17 4 6=true /\
 high_test ka 9 0 (openH ka)=(true,true) /\ upper_res ka 9 0 1=3%Z.
Proof.
 intro K. assert (A:forallb openTest (seq 8 10)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in A. specialize (A ka ltac:(apply in_seq;lia)).
 unfold openTest in A. destruct (high_test ka 9 0 (openH ka)) as [a b].
 rewrite !Bool.andb_true_iff in A. destruct A as (((A1 & A2) & A3 & A4) & A5).
 subst a b. split;[exact A1|]. split;[exact A2|]. split;[reflexivity|].
 apply Z.eqb_eq. exact A5.
Qed.
Lemma open_width ka d : 8<=ka -> d<=9 -> 2*S (ka+d)<=P0K ka.
Proof.
 intros K D. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Lemma open_height ka : 8<=ka -> 2*S (openH ka)<=P0K ka.
Proof.
 intro K. unfold openH. destruct (ka =? 15);apply open_width;lia.
Qed.
Lemma open_window ka : 8<=ka<=17 ->
 highWindow ka (openH ka) (ka+5) (upper_res ka 9 0 (S (openH ka))).
Proof.
 intro K. apply (proj1 (high_numeric ka 9 0 (openH ka) ltac:(lia)
   ltac:(unfold upperP,openH;pose proof (lin3e38_win.P2_ka ka ltac:(lia));destruct (ka =? 15);lia))).
 exact (proj1 (proj2 (proj2 (open_tests ka K)))).
Qed.
Lemma window17 ka : 6<=ka -> (window ka 17 2 2 <-> ka<=17).
Proof.
 intro K. unfold window,largeExp,margin,smallIndex.
 pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). lia.
Qed.
End lin3i26_tests.

Module lin3h01_single.
Import lin3e137_cnt.
Local Open Scope nat_scope.
Lemma irr_less m : cntA m false=S (cntA m true).
Proof.
 unfold cntA. pose proof (kL_ge m). destruct (Nat.even m);lia.
Qed.
End lin3h01_single.

Module lin3h03_start.
Import Individual62 lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e96_ind lin3e137_cnt lin3e196_short lin3e196_born lin3e17_val lin3c3_marker
 lin3e204_room lin3e205_pair lin3e209_drop lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e201_law lin3e201_apply lin3e202_path lin3e203_ret
 lin3e203_parent lin3e209_supply lin3e328_opening lin3e360_open lin3h01_single lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma irr_residual m Fb :
 lin3e205_pair.residual m true (Lres m Fb)=from_index m Fb 5.
Proof.
 unfold lin3e205_pair.residual,from_index.
 replace (cntA m false-5) with (cntA m true-4) by (rewrite (irr_less m);lia).
 reflexivity.
Qed.
Definition irrRear n g V r :=
 end_train (sizeV (t0 n)) (remains (sizeV (t0 n)) V (g-needed (t0 n))) r.
Definition irrBack n g x y V u c r :=
 let ka:=S (S n)+2 in
 end_train (tsize (P0K ka)) (lin3e209_drop.afterV ka 1 x y u c) (mk6 *> irrRear n g V r).
Definition irr_started n Fb g r src :=
 let ka:=S (S n)+2 in let p:=P0K ka in
 exists x y V u c v,
 (4*power (tsize p)<=Z.of_nat y<=3*p4 (S (sizeV (t0 n))))%Z /\
 (0<=backI (PbK ka) (atV ka 1) x)%Z /\
 (0<=V<=p4 (S (sizeV (t0 n))))%Z /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 birth_cost p c /\ c<=4 /\
 (p4 (S (tsize p))<=Z.of_nat v<=3*p4 (S (tsize p)))%Z /\
 src -[tm]->+ lin3w_wipe.CHr (from_index (S n) Fb 5) [2;v] [Tp] (irrBack n g x y V u c r).
Theorem irr_start n u Fb gd g r src : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 needed (t0 n)<=g -> roomV (t0 n) g ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 irr_started n Fb g r src.
Proof.
 intros E D F G B.
 destruct (opening_at n u Fb gd g r src E D F G B)
   as (x & y & V & Y & X & W & u0 & c & v & U & C & C4 & Vb & Run).
 exists x,y,V,u0,c. exists v. rewrite irr_residual in Run.
 exact (conj Y (conj X (conj W (conj U (conj C (conj C4 (conj Vb Run))))))).
Qed.
End lin3h03_start.

Module lin3h04_contact.
Import Individual62 lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3b1_jump lin3e82_word lin3e107_cfold lin3e17_val lin3e190_merge lin3c3_marker
 lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e197_span lin3e216_room lin3e361_merge lin3e361_end lin3e361_train lin3e136_gap lin3e213_contact
 lin3e38_lvk lin3e82_tok lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e203_ret lin3e213_pair lin3e214_end lin3e214_five
 lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e126_foldz lin3e218_space lin3e218_limit lin3e218_zero
 lin3e9_inv lin3e218_return lin3e93_sweep lin3e218_pair.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem merge_short q g b l r : short_space q g ->
 (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b)%Z ->
 exists X n h, data KE [] (sizeE q) (valueE q g-Z.of_nat b)%Z (trainBill q g+b) X n h /\
 near q g l b r -[tm]->* packet KE [] X l n h r.
Proof.
 intros F D. pose proof (exit_scale q g F) as ((L & U) & A).
 pose proof (four_pos (S q)). set (z:=Z.to_nat (p4 (S q))).
 assert (Zb:Z.of_nat z=p4 (S q)) by (unfold z;lia).
 assert (G:z+12*sizeE q<=b) by lia.
 pose proof (proj1 (train_end _ _ (N.of_nat z) F ltac:(lia))) as T.
 destruct (W0_facts q ltac:(destruct F;lia)) as (_ & L0 & NE & Eq & _).
 assert (P:Rep (K1,[0],q,headI q g) (W0 q) (N.of_nat g)).
 { split;[exact NE|]. split;[exact L0|]. split;[reflexivity|]. unfold Eh,headI. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OA (dtsN (S q)) (N.of_nat z)) _ T _ _ P l 2 ([S0]^^(b-z) *> r))
  as (X & N & n & (NX & LX & HX & V) & Run & Cost).
 cbn [clS olen1] in Cost. rewrite !Nat2N.id in Cost.
 exists X,n,(N.to_nat N+(b-z)). split.
 - unfold Eh in V. change (hv []) with 0%Z in V.
   split;[exact NX|]. split;[exact HX|]. split;[exact LX|].
   split;[split;rewrite LX;lia|]. split;[lia|unfold full,trainBill;lia].
 - unfold near,lin3e197_span.behind. rewrite Eq. replace (S q-1) with q by lia.
   rewrite dts_train by (destruct F;lia).
   cbn [objsV] in Run. rewrite !Nat2N.id,dtsN_S in Run.
   cbn [List.map trainR] in Run. rewrite lin3e0_fastphi.LpF_eq,LpN_eq in Run.
   replace (N.to_nat (6*N.of_nat (Lp q))) with (6*Lp q) in Run by lia.
   replace b with (z+(b-z)) at 1 by lia. unfold packet. rewrite !zsplit. exact Run.
Qed.
Local Open Scope Z_scope.
Lemma upper_wide q p d : (10<=p /\ p<=q<=3*p)%nat ->
 3*value q d <= 5*p4 q ->
 3*(trainOut q p d+2) <= 5*p4 (p+q).
Proof.
 intros (A & B) H. unfold trainOut.
 pose proof (trv_formula p (value q d)).
 pose proof (scale_square _ A).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) H).
 rewrite p4plus. nia.
Qed.
Lemma value_wide q g : short_space q g ->
 3*valueE q g<=5*p4 (sizeE q) /\ 30*p4 (tailSize q)<=valueE q g.
Proof.
 intros F. pose proof F as (H & G & U).
 split;[|exact (proj1 (proj2 (train_end q g (Z.to_N (p4 (S q))) F
    ltac:(pose proof (four_pos (S q));lia))))].
 destruct (short_value q g F) as (_ & _ & LI & _).
 pose proof (trv_formula (S q) (shift0 (headI q g))) as TR.
 unfold valueE,tailI in *. unfold sizeE,tailSize.
 replace (3+(S q+q))%nat with (3+(q+S q))%nat by lia.
 replace (S q+q)%nat with (q+S q)%nat by lia.
 rewrite !lin3e214_end.p4plus. change (p4 3) with 64.
 pose proof (four_pos q) as Pw.
 rewrite fourS in *. set (w:=p4 q) in *.
 set (I:=shift0 (headI q g)) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ w ltac:(lia) LI) as M.
 set (T0:=trv (S q) I) in *.
 ring_simplify in M. ring_simplify in TR. ring_simplify. nia.
Qed.
Local Open Scope nat_scope.
Lemma choose_wide p q V y :
 10<=p /\ p<=q<=3*p -> bres V=2 ->
 (2<=V)%Z -> (3*(V+2)<=5*p4 (p+q))%Z -> (p4 p<=Z.of_nat y)%Z ->
 let z:=p+q in let k:=pay z in
 k+12*S z<=y /\ (12*Z.of_nat (S z)<=nextV z V k)%Z /\
 vendV (KE,[],z,V) (N.of_nat k) =
 Some (KE,[0],S z,nextV z V k).
Proof.
 intros A R H U Y z k.
 destruct (price _ _ A) as (P & T). pose proof (enough _ _ A) as D.
 fold z in P,T,D,U.
 assert (X:(0<=toll z)%Z) by (unfold toll,mdeZ;nia).
 assert (E:Z.of_nat k=toll z) by (unfold k,pay;lia).
 split;[lia|]. split;[unfold nextV,dvValue;lia|].
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv []) with 0%Z.
 unfold toll in P,D,E. unfold nextV,dvValue. assert (1<=z) by (unfold z;lia).
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
Theorem dv_stop_wide q p d B l y r last :
 10<=p /\ p<=q<=3*p ->
 (3*value q d <= 5*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 testO q p d B y /\ last -[tm]->* stopO q p d B l y r.
Proof.
 intros A H G (R & U & X & n & L & E & M & ->).
 set (z:=p+q) in *. set (V:=trainOut q p d) in *.
 set (k:=pay z). set (b:=y-k).
 pose proof (upper_wide q p d A H) as T.
 destruct (choose_wide _ _ _ _ A R ltac:(pose proof (four_pos 0);lia) T G) as (Y & P & D).
 fold z k in Y,P,D. assert (Y0:k+b=y) by (unfold b;lia).
 assert (RX:Rep (KE,[],z,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;unfold z in *;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ D _ _ RX l n ([S0]^^b *> r)) as (W & J & m & F & X1 & C).
 rewrite Nat2N.id in X1,C. cbn [clS] in C.
 destruct F as (NE & LW & HH & EW).
 unfold Eh in EW. change (hv [0]) with 0%Z in EW.
 assert (W1:data KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b)).
 { split;[exact NE|]. split;[exact HH|]. split;[exact LW|].
   split;[split;rewrite LW;unfold b;lia|]. split.
   - unfold nextV in *. lia.
   - unfold full,massO. lia. }
 destruct (discard KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b) l r
    ltac:(discriminate) W1) as (s & t & h & K & J1 & O & M1 & X2).
 destruct (to_boundary _ _ _ _ _ _ l r K J1 O M1) as (Z0 & X3).
 split;[exact Z0|]. unfold packet in X2. rewrite zsplit in X2.
 unfold endpart. rewrite <-Y0 at 1. rewrite zsplit.
 eapply evstep_trans;[exact X1|]. exact (evstep_trans _ _ _ _ X2 X3).
Qed.
Lemma next_reserve_wide q p d y t :
 10<=p /\ p<=q<=3*p -> (3*value q d<=5*p4 q)%Z ->
 t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 let z:=p+q in
 (p4 t+16*Z.of_nat (S z)+24 <=nextV z (trainOut q p d) y)%Z.
Proof.
 intros A H L Y z. pose proof (upper_wide _ _ _ A H) as T.
 pose proof (compare_p4 (t+4) z ltac:(unfold z;lia)) as C4.
 rewrite lin3e214_end.p4plus in C4. change (p4 4) with 256%Z in C4.
 pose proof (four_pos t).
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z;lia)) as M.
 rewrite <-p4_eq in M. unfold nextV,dvValue. fold z in T,Y. lia.
Qed.
Theorem next_contact_wide q p d B y t l h r :
 10<=p /\ p<=q<=3*p -> (3*value q d<=5*p4 q)%Z ->
 1<=t -> t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 testO q p d B y ->
 PairInvO (S (p+q)) t (newDebt q p d y) (massO p B y) l (endpart h r)
   (stopO q p d B l y (mk6 *> end_train t h r)).
Proof.
 intros A H T L G R.
 pose proof (next_reserve_wide _ _ _ _ _ A H L G) as X.
 pose proof (four_pos t).
 pose proof (high_index (p+q) (trainOut q p d) y (massO p B y) R ltac:(lia)) as J.
 unfold PairInvO,oddValue. cbv zeta.
 assert (E:oddU (S (p+q)) (newDebt q p d y)=posO (p+q) (trainOut q p d) y)
  by (unfold oddU,newDebt,lin3e194_cut.deficit,familyO;ring).
 rewrite E. split;[exact R|]. split;[exact J|]. split.
 - unfold newDebt. unfold testO,Result in R. cbv zeta in R.
   destruct R as (_ & _ & _ & [Z|Z]);lia.
 - split;[unfold posO;lia|]. unfold stopO. rewrite split_train by exact T. reflexivity.
Qed.
Definition rearPair n y h r :=
 let ka:=S (S n)+2 in
 mk6 *> end_train (countT ka) y (mk6 *> end_train (sizeV (t0 n)) h r).
Definition contactD q g b := (valueE q g-Z.of_nat b-lin3e213_contact.base (sizeE q))%Z.
Definition contactE n g b y :=
 let ka:=S (S n)+2 in newDebt (sizeM ka) (countT ka) (contactD (PK ka) g b) y.
Definition contactV n g b y :=
 let ka:=S (S n)+2 in
 trv (sizeV (t0 n)) (oddValue (S (height ka)) (contactE n g b y)).
Definition contactB n g b y :=
 let ka:=S (S n)+2 in
 massO (countT ka) (trainBill (PK ka) g+b) y+trainMass (sizeV (t0 n)).
Definition contactOut n g b y l X h r :=
 returned0 (depth n) (contactV n g b y) (contactB n g b y) l X h r.
Theorem short_contact n g b y h l X r :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat y<=p4 (height ka))%Z -> slack (depth n) h ->
 ((196*p4 (depth n)<=Z.of_nat (residue0 (depth n) (contactV n g b y) h))%Z /\
  16*depth n<=count0 (depth n) (contactV n g b y) (contactB n g b y)) /\
 near q g (ls l (btoks [X])) b (rearPair n y h r) -[tm]->+
 contactOut n g b y l X h r.
Proof.
 intros ka q F (B0 & B1) (Y0 & Y1) A.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 destruct (value_wide q g F) as (Cap & Low).
 set (t:=sizeV (t0 n)). set (left:=ls l (btoks [X])).
 set (d:=contactD q g b). set (B:=trainBill q g+b).
 set (rest:=endpart y (mk6 *> end_train t h r)).
 destruct (merge_short q g b left (rearPair n y h r) F B0) as (W & n0 & h0 & Dt & Run1).
 assert (Vd:value (sizeE q) d=(valueE q g-Z.of_nat b)%Z) by (unfold value,d,contactD;lia).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 pose proof (lin3e38_lvk.p4_lin (countT ka) ltac:(unfold countT,tsize;lia)) as Lin.
 rewrite <-p4_eq in Lin. rewrite fourS in CP,B1.
 pose proof (base_range (sizeE q)) as BR.
 assert (SZ:(Z.of_nat (sizeE q)<=2*Z.of_nat (countT ka))%Z)
   by (unfold q,sizeE,tailSize,countT,tsize,PK;lia).
 pose proof (four_pos (countT ka)) as Pc.
 assert (Dpos:(0<d)%Z) by (unfold d,contactD;lia).
 rewrite <-Vd in Dt.
 destruct (canonical _ _ _ _ _ _ left (rearPair n y h r) Dpos Dt) as (Rdy & Run2).
 destruct (ranges ka K) as (E & _ & _).
 assert (P0:PairInv (sizeM ka) (countT ka) d B left rest
    (point (sizeM ka) d B left (rearPair n y h r))).
 { split;[split;[unfold sizeM,PEof;lia|rewrite <-SM,Vd;lia]|].
   split;[rewrite <-SM;exact Rdy|].
   unfold rearPair. fold ka t. rewrite split_train by lia. reflexivity. }
 pose proof P0 as P1. rewrite E in P1.
 assert (Gp:28*sizeM ka+36<=gap (firstT ka)).
 { pose proof (gapZ (firstT ka)) as GZ. rewrite <-E in GZ. lia. }
 destruct (across_train _ _ _ _ _ _ _ P1 Gp) as (mid & last & R3 & _ & R4 & Tail).
 rewrite <-E in Tail.
 assert (Hi:(3*value (sizeM ka) d<=5*p4 (sizeM ka))%Z) by (rewrite <-SM,Vd;lia).
 destruct (dv_stop_wide _ _ _ _ _ _ _ _ (train_sizes ka K) Hi Y0 Tail) as (Test & R5).
 destruct (scale_room n) as (D & Eh & _). fold ka t in D,Eh.
 pose proof (next_contact_wide _ _ _ _ _ t left h r (train_sizes ka K) Hi
   ltac:(lia) Eh Y1 Test) as PO.
 destruct (older_sizes n) as (Q & _). fold ka t in Q.
 pose proof (four_pos 0) as Pos.
 assert (U:(0<=trainOut (sizeM ka) (countT ka) d)%Z)
   by (destruct Tail as (_ & U & _);lia).
 pose proof (second_credit (sizeM ka) (countT ka) d y t D
    ltac:(unfold height in Q;lia) U) as Cr.
 destruct (second_train n _ _ _ _ _ PO) as (out & R6 & Tl).
 destruct (clear_dv (S (height ka)) t (newDebt (sizeM ka) (countT ka) d y) _ _ _ _ _
    ltac:(lia) Cr A Tl) as (Gf & R7).
 destruct (from_zero (depth n) (contactV n g b y) (contactB n g b y) l X h r Gf) as (Bd & R8).
 split.
 - split;[exact Bd|]. apply counter_lower. exact Cr.
 - unfold contactOut.
   eapply evstep_progress_trans;[exact Run1|].
   eapply evstep_progress_trans;[exact Run2|].
   rewrite SM.
   eapply evstep_progress_trans;[exact R3|].
   eapply evstep_progress_trans;[exact R4|].
   eapply evstep_progress_trans;[exact R5|].
   eapply evstep_progress_trans;[exact R6|].
   eapply evstep_progress_trans;[exact R7|]. exact R8.
Qed.
End lin3h04_contact.

Module lin3h04_relay.
Import Individual62 lin3e17_law lin3e216_room lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e216_five lin3e218_return lin3e221_place
 lin3e92_inv lin3e219_cost lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma placed_gap n i m :
 let ka:=S (S n)+2 in
 (3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z -> (0<=remT ka i 2)%Z ->
 (2*p4 (lin3e218_return.depth n)<=Z.of_nat (gapAfter ka i 0 m))%Z.
Proof.
 intros ka M T. pose proof (kr_max ka ltac:(unfold ka;lia)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 (S (S (S (PK ka)))) (lin3e218_return.depth n)
   ltac:(unfold lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as C.
 rewrite !fourS in C.
 pose proof (four_pos (PK ka)).
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e137_cnt.cntA P0K PK.
End lin3h04_relay.

Module lin3h05_relay.
Import Individual62 lin3e17_law lin3e79_room lin3e216_room lin3e213_contact lin3e38_lvk lin3e213_train lin3e218_space lin3e218_limit lin3e218_zero
 lin3m2_ahalf lin3e218_return lin3e225_path lin3e225_resume lin3e226_space lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma exit_funds2 n V h c b :
 (0<=V)%Z -> lin3e218_space.slack (exitSize n) h -> c<=4 ->
 Z.of_nat b=(Z.of_nat (residue0 (lin3e218_return.depth n) V h)-chargeChild (childP n) c)%Z ->
 (32*p4 (exitSize n)<=Z.of_nat b)%Z.
Proof.
 intros Vp S0' C E.
 destruct (exit_scale n) as (P & _ & J).
 pose proof (compare_p4 _ _ (proj1 J)) as F.
 pose proof (base_range (width0 (lin3e218_return.depth n))) as T.
 pose proof (proj1 (cOv_spec (width0 (lin3e218_return.depth n)))).
 pose proof (KdU_bnd (childP n) ltac:(lia)) as K.
 pose proof (lin3e17_law.LpN_Z (childP n)) as D0.
 unfold childP in D0. rewrite <-p4_eq,!fourS in D0.
 fold (childP n) in D0.
 pose proof (lin3e38_lvk.p4_lin (lin3e218_return.depth n) ltac:(unfold childP in P;lia)) as L.
 rewrite <-p4_eq in L.
 unfold lin3e218_space.slack in S0'. unfold residue0,free0,chargeChild,lin3e218_limit.credit in E.
 unfold width0 in *. lia.
Qed.
End lin3h05_relay.

Module lin3h21_width.
Import Individual62 lin3r_rules lin3k_phi lin3e96_ind lin3e35_cst lin3e218_space lin3e218_zero lin3e218_return lin3e221_place lin3e221_loop
 lin3h04_contact lin3e223_place lin3e369_relay lin3e370_prime lin3e225_path lin3e225_resume lin3e226_space lin3e227_start lin3b2_rle lin3e20_zone
 lin3e532_budget lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma charge_floor p c : 1<=p -> (-5*Z.of_nat p<=chargeChild p c)%Z.
Proof.
 intro Hp. unfold chargeChild.
 pose proof (lin3d18_frame.UO_nonneg p _ (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as U.
 fold (lin3d25_comp.Uout p) in U.
 rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen p Hp).
 pose proof (lin3e35_cst.kapG_le 1 p) as Kp. lia.
Qed.
Definition irr_tagged3 n Fb g r src :=
 let ka:=level n in let z:=lin3e218_return.depth n in
 exists y b Rt dst e b0 Y Hh s,
 let V:=contactV n e b0 Y in let m:=count0 z V (contactB n e b0 Y) in
 let y1:=remainderAt ka 9 0 (gapAfter ka 9 0 m) s in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\ (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(Z.of_nat y1+Z.of_nat Hh) mod 4)%Z /\
 (forall res, exitSize n<=res -> lin3e218_space.ample res g ->
   lin3e532_budget.creditAt res (exitSize n) b) /\
 tailAt n b r=den Rt 0inf /\ src -[tm]->+ dst /\
 RelayAt n true 16 17 2 (Lres (S n) Fb) (denZ (upperP ka) (zStart ka y) Rt) dst.
End lin3h21_width.

Module lin3i26_chain.
Import Individual62 lin3r_rules lin3e35_kap lin3e92_inv lin3e213_pair lin3e223_place lin3e223_return lin3e223_eight lin3e224_cross lin3e93_sweep
 lin3e216_room lin3e221_place lin3e222_child lin3e222_pair lin3e223_cycle lin3e223_lower lin3e224_rear lin3e224_merge lin3e224_class lin3e225_gap
 lin3e486_front lin3e492_quick lin3e493_land lin3e494_front lin3e494_place lin3e494_cycle lin3e495_res lin3e496_relay lin3e497_join lin3e498_band
 lin3e498_cross lin3e498_merge lin3e500_up.
Local Open Scope nat_scope.
Definition openStack ka l :=
 two_in ka 7 (two_in ka 9 (two_in ka 11 (two_in ka 13 (four_pairs ka 9 l)))).
Theorem open_chain ka m l R z d1 d2 h :
 6<=ka -> S (S (sizeM ka))<=z -> upperP ka+5<=z ->
 sufficient ka m -> (2*p4 z<=Z.of_nat (gapAfter ka 9 0 m))%Z ->
 2*S (ka+d1)<=P0K ka -> next_test_at ka 9 2 d1=true ->
 2*S (ka+d2)<=P0K ka -> next_test_at ka 17 4 d2=true ->
 2*S h<=P0K ka -> highWindow ka h (ka+5) (upper_res ka 9 0 (S h)) ->
 let W:=gapAfter ka 9 0 m in
 exists s x u v rho b,
 let g:=cycleRear ka 9 0 W in let y:=upperRemainder ka s g in
 let dd:=balanced ka (remT ka 9 2) in
 carryData ka 9 0 s x /\ carryData ka 17 2 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 y<=W /\ highBand ka dd /\ highPaid ka dd rho b /\
 (forall w, 2*w<=P0K ka -> (dd mod p4 w)%Z=upper_res ka 9 0 w) /\
 returned ka 7 0 (openStack ka l) m R -[tm]->+
 highState ka l (stripe ka 23 4) (bigToken u v) y R rho b.
Proof.
 intros K Z1 Z2 Suf Wlo D1 T1 D2 T2 Hh HW W.
 assert (H3:3<=ka) by lia.
 destruct (early_placement ka 7 0 m (two_in ka 9 (two_in ka 11 (two_in ka 13 (four_pairs ka 9 l)))) R
   K ltac:(lia) ltac:(lia) Suf) as (_ & _ & Place).
 change (7+2) with 9 in Place. fold W in Place.
 destruct (early_cycle ka 9 0 W (four_pairs ka 9 l) R z K ltac:(lia) ltac:(lia) ltac:(lia) Z1 Wlo)
   as ((B & E) & (T & A) & rho & m1 & M1 & Go).
 change (9+2) with 11 in Go. change (9+4) with 13 in Go. change (9+6) with 15 in *.
 set (g:=cycleRear ka 9 0 W) in *.
 destruct (tested_ascent ka 9 2 d1 (produced ka 9 0) rho m1 g (four_pairs ka 9 l) (stripe ka 15 2) R
   K ltac:(clear;lia) ltac:(unfold lin3e92_inv.expOK;(clear;lia)) ltac:(clear - K;lia) D1 T1 B M1 E T)
   as (_ & s & x & C & Up1).
 change (9+6) with 15 in *.
 destruct (through_relay ka 9 0 s x g l R z K ltac:((clear; lia)) ltac:(clear - K;lia) ltac:(clear;lia) C Z2 A)
   as (U & (G1 & G2) & (P1 & P2) & rho2 & b2 & Pay & Path).
 change (9+8) with 17 in *. change (17+6) with 23 in *. change (9+6) with 15 in *.
 set (f:=newGap ka 17 2 s x) in *.
 set (y:=upperRemainder ka s g) in *.
 destruct (tested_ascent ka 17 4 d2 (produced ka 17 2) rho2 b2 f l (stripe ka 23 4) (nextRear ka y R)
   K ltac:((clear; lia)) ltac:(unfold lin3e92_inv.expOK;(clear; lia)) ltac:((clear - K; lia)) D2 T2 G1 Pay G2 P1)
   as (_ & u & v & V & Up2).
 change (17+6) with 23 in *.
 destruct (relay_balance ka 9 0 s x u v K ltac:(clear - K;lia) C V) as (Eb & Tb).
 change (9+8) with 17 in *. change (2+0) with 2 in *. fold f in Eb,Tb.
 assert (L:4100<=y).
 { pose proof (compare_p4 8 z ltac:(unfold upperP,lin3e20_zone.Pnx in Z2;(clear - Z2; lia))) as Q.
   change (65536<=p4 z)%Z in Q. destruct U as (U & _). clear - U Q. lia. }
 pose proof (early_band ka 9 0 K ltac:(unfold lin3e92_inv.expOK;(clear; lia)) ltac:((clear - K; lia))) as Bd.
 pose proof (Tb (S h) Hh) as Res. rewrite p4_eq in Res.
 destruct (moving_merge ka l (stripe ka 23 4) u v f y R h (ka+5)
   (upper_res ka 9 0 (S h)) H3 (proj1 V) L (eq_ind_r (highBand ka) Bd Eb) Res HW)
   as (rho3 & b3 & Paid & Step).
 rewrite Eb in Paid.
 exists s,x,u,v,rho3,b3. cbv zeta. fold W g y.
 split;[exact C|]. split;[exact V|]. split;[exact U|]. split.
 { pose proof (shrink_upper ka s g H3 (proj1 C)) as S1. fold y in S1.
   destruct (early_data ka 11 3 K ltac:((clear; lia)) ltac:((clear - K f; lia))) as (_ & [A0 _] & _).
   pose proof (shrink_merge ka 11 3 W H3 ltac:((clear - A0 f; lia))) as S2.
   change (g<=W) in S2. (clear - S1 S2 W f g y; lia). }
 split;[exact Bd|]. split;[exact Paid|]. split.
 { intros w Hw. rewrite <-Eb. exact (Tb w Hw). }
 eapply progress_trans;[exact Place|]. eapply progress_trans;[exact Go|].
 eapply progress_trans;[exact Up1|]. eapply progress_trans;[exact Path|].
 eapply progress_trans;[exact Up2|exact Step].
Qed.
End lin3i26_chain.

Module lin3h03_near.
Import Individual62 lin3r_round lin3w_wipe lin3e137_cnt lin3e205_turn lin3e360_open.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma seven_pair m Fb s r : lin3w_wipe.CHr (from_index m Fb 7) [2;s] [Tp] r =
 input (S m+2) 7 s (from_index m Fb 9) r.
Proof.
 rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
 reflexivity.
Qed.
End lin3h03_near.

Module lin3h04_return.
Import Individual62 lin3e116_abs lin3e216_room lin3e361_end lin3e213_contact lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply
 lin3e213_pair lin3e214_end lin3e216_five lin3e361_train lin3h04_contact lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma contact_floor ka g b :
 let q:=PK ka in (3<=ka)%nat -> short_space q g ->
 0<=Z.of_nat b<=3*p4 (S (countT ka)) ->
 value (sizeM ka) (contactD q g b)=valueE q g-Z.of_nat b /\
 p4 (lin3e216_five.height ka)<=3*trainOut (sizeM ka) (countT ka) (contactD q g b).
Proof.
 intros q K F (B0 & B1).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 assert (Vd:value (sizeM ka) (contactD q g b)=valueE q g-Z.of_nat b)
   by (unfold value,contactD;rewrite SM;lia).
 split;[exact Vd|].
 destruct (value_wide q g F) as (_ & Low).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 unfold trainOut. rewrite Vd.
 pose proof (trv_formula (countT ka) (valueE q g-Z.of_nat b)) as TR.
 unfold lin3e216_five.height. rewrite <-SM. unfold sizeE.
 replace (countT ka+(3+tailSize q))%nat with (3+(countT ka+tailSize q))%nat by lia.
 rewrite !lin3e214_end.p4plus. change (p4 3) with 64.
 rewrite fourS in CP,B1.
 pose proof (four_pos (countT ka)) as Pc.
 set (P1:=p4 (countT ka)) in *. set (T:=p4 (tailSize q)) in *.
 set (val:=valueE q g-Z.of_nat b) in *.
 assert (LV:27*T<=val) by (unfold val;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ P1 ltac:(lia) LV) as M1.
 assert (LP:4*P1<=T) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ P1 ltac:(lia) LP) as M2.
 set (TT:=trv (countT ka) val) in *. nia.
Qed.
Local Open Scope nat_scope.
End lin3h04_return.

Module lin3h05_value.
Import Individual62 lin3r_round lin3c3_marker lin3e216_room lin3e361_merge lin3e361_end lin3e361_train lin3e213_contact lin3e38_lvk lin3e213_train
 lin3e35_kap lin3e36_res lin3e20_zone lin3e209_supply lin3e203_ret lin3e213_pair lin3e214_five lin3e216_gap lin3e203_parent lin3e201_apply
 lin3e216_five lin3e217_train lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3e218_return lin3e93_sweep lin3h04_contact lin3e225_return
 lin3e225_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma contact_value n g b y h (l:side) (X:N) (r:side) :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (p4 (S q)+12*Z.of_nat (sizeE q)<=Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat y<=p4 (height ka))%Z -> slack (depth n) h ->
 (0<=contactV n g b y)%Z.
Proof.
 intros ka q F (B0 & B1) (Y0 & Y1) A.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (SM:sizeE q=sizeM ka) by (unfold q,sizeE,tailSize,sizeM,PEof;lia).
 destruct (value_wide q g F) as (Cap & Low).
 set (t:=sizeV (t0 n)). set (left:=ls l (btoks [X])).
 set (d:=contactD q g b). set (B:=trainBill q g+b).
 set (rest:=endpart y (mk6 *> end_train t h r)).
 destruct (merge_short q g b left (rearPair n y h r) F B0) as (W & n0 & h0 & Dt & Run1).
 assert (Vd:value (sizeE q) d=(valueE q g-Z.of_nat b)%Z) by (unfold value,d,contactD;lia).
 pose proof (compare_p4 (S (countT ka)) (tailSize q)
   ltac:(unfold countT,tsize,q,tailSize,PK;lia)) as CP.
 pose proof (lin3e38_lvk.p4_lin (countT ka) ltac:(unfold countT,tsize;lia)) as Lin.
 rewrite <-p4_eq in Lin. rewrite fourS in CP,B1.
 pose proof (base_range (sizeE q)) as BR.
 assert (SZ:(Z.of_nat (sizeE q)<=2*Z.of_nat (countT ka))%Z)
   by (unfold q,sizeE,tailSize,countT,tsize,PK;lia).
 pose proof (four_pos (countT ka)) as Pc.
 assert (Dpos:(0<d)%Z) by (unfold d,contactD;lia).
 rewrite <-Vd in Dt.
 destruct (canonical _ _ _ _ _ _ left (rearPair n y h r) Dpos Dt) as (Rdy & Run2).
 destruct (ranges ka K) as (E & _ & _).
 assert (P0:PairInv (sizeM ka) (countT ka) d B left rest
    (point (sizeM ka) d B left (rearPair n y h r))).
 { split;[split;[unfold sizeM,PEof;lia|rewrite <-SM,Vd;lia]|].
   split;[rewrite <-SM;exact Rdy|].
   unfold rearPair. fold ka t. rewrite split_train by lia. reflexivity. }
 pose proof P0 as P1. rewrite E in P1.
 assert (Gp:28*sizeM ka+36<=gap (firstT ka)).
 { pose proof (gapZ (firstT ka)) as GZ. rewrite <-E in GZ. lia. }
 destruct (across_train _ _ _ _ _ _ _ P1 Gp) as (mid & last & R3 & _ & R4 & Tail).
 rewrite <-E in Tail.
 assert (Hi:(3*value (sizeM ka) d<=5*p4 (sizeM ka))%Z) by (rewrite <-SM,Vd;lia).
 destruct (dv_stop_wide _ _ _ _ _ _ _ _ (train_sizes ka K) Hi Y0 Tail) as (Test & R5).
 destruct (scale_room n) as (D & Eh & _). fold ka t in D,Eh.
 pose proof (next_contact_wide _ _ _ _ _ t left h r (train_sizes ka K) Hi
   ltac:(lia) Eh Y1 Test) as PO.
 destruct (older_sizes n) as (Q & _). fold ka t in Q.
 pose proof (four_pos 0) as Pos.
 assert (U:(0<=trainOut (sizeM ka) (countT ka) d)%Z)
   by (destruct Tail as (_ & U & _);lia).
 pose proof (second_credit (sizeM ka) (countT ka) d y t D
    ltac:(unfold height in Q;lia) U) as Cr.
 destruct (second_train n _ _ _ _ _ PO) as (out & R6 & Tl).
 destruct Tl as (_ & U2 & _).
 pose proof (four_pos 0) as P00.
 unfold contactV,contactE. cbv zeta in U2 |- *. unfold d,t,q,ka in U2 |- *. lia.
Qed.
Import lin3e363_upper.
Lemma contact_count n g b y :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (Z.of_nat y<=p4 (height ka))%Z -> (0<=contactV n g b y)%Z ->
 (Z.of_nat (count0 (depth n) (contactV n g b y) (contactB n g b y))<=110*p4 (depth n))%Z.
Proof.
 intros ka q F B Y V.
 destruct (upper_scales n) as (D & T & L & W). cbv zeta in D,T,L,W. change (lin3e221_loop.level n) with ka in D,T,L.
 assert (Z0:5<=depth n) by (unfold depth,sizeV;lia).
 pose proof (return_cost q g F) as C. cbv zeta in C.
 pose proof (compare_p4 q (depth n) ltac:(unfold q;lia)) as C1.
 pose proof (compare_p4 _ _ T) as C2. pose proof (compare_p4 _ _ L) as C3.
 pose proof (four_pos (depth n)) as Pz.
 unfold contactB. fold ka q.
 apply (return_limit (depth n) (trainBill q g+b) (countT ka) (sizeV (t0 n)) y
   (contactV n g b y) Z0 (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) T) W);[lia|lia|exact V].
Qed.
End lin3h05_value.

Module lin3h21_exact.
Import Individual62 lin3r_rules lin3t_round lin3e96_ind lin3b1_jump lin3r20_round lin3e196_short lin3e190_merge lin3c3_marker lin3e204_room
 lin3e197_span lin3e216_room lin3e361_end lin3e136_gap lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e209_supply
 lin3e209_drop lin3e203_ret lin3e36_resK lin3e213_pair lin3e115_entry lin3e83_law lin3e214_rear lin3e216_gap lin3e203_parent lin3e201_apply
 lin3e201_law lin3e216_five lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3e218_return lin3e360_range lin3e361_credit lin3e360_next
 lin3e360_drop lin3e361_merge lin3e361_train lin3e360_open lin3e360_pair lin3h03_start lin3h03_near lin3e360_gap lin3e365_bound lin3e137_cnt
 lin3e219_value lin3e221_place lin3e221_loop lin3e368_origin lin3h04_contact lin3e93_sweep lin3h04_return lin3h05_value.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma irr_rear3 n g x y V u c r :
 let ka:=S (S n)+2 in let p:=P0K ka in
 4<=i0K ka ->
 (4*power (tsize p)<=Z.of_nat y<=3*p4 (S (lin3e203_parent.sizeV (t0 n))))%Z ->
 (0<=backI (PbK ka) (atV ka 1) x)%Z ->
 (0<=V<=p4 (S (lin3e203_parent.sizeV (t0 n))))%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z -> c<=4 ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 exists Y H,
 (p4 (countT ka)<=Z.of_nat Y<=p4 (lin3e216_five.height ka))%Z /\
 lin3e218_space.slack (lin3e218_return.depth n) H /\
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
   lin3e218_space.slack z2 H) /\
 mk6 *> irrBack n g x y V u c r = rearPair n Y H r /\ H<=g.
Proof.
 intros ka p I (Y & Y1) X WV U C Room.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (rear_bound ka 1 x y u c K I Y U) as Z.
 pose proof (lin3e216_gap.gap_ceiling ka 1 x y u c K I C X U) as Y2.
 pose proof (proj2 (proj2 (scale_room n))) as D2.
 change (3*p4 (S (lin3e203_parent.sizeV (t0 n)))<=p4 (lin3e216_five.height ka))%Z in D2.
 exists (lin3e209_drop.afterV ka 1 x y u c).
 exists (remains (lin3e203_parent.sizeV (t0 n)) V (g-lin3e201_law.needed (t0 n))).
 split;[split;[exact Z|lia]|]. split.
 - exact (slack_bound (t0 n) _ _ _ (proj1 (sizes n)) (Nat.le_add_r _ _) Room (proj2 WV)).
 - split;[|split;[reflexivity|]].
   + intros z2 S2 A2.
     exact (slack_bound (t0 n) _ _ _ (proj1 (sizes n)) S2 A2 (proj2 WV)).
   + pose proof (four_pos (S (lin3e203_parent.sizeV (t0 n)))) as P4. destruct WV as [V0 _].
     unfold lin3e203_ret.remains,lin3e136_gap.gdead. clear - P4 V0. lia.
Qed.
Theorem irr_exact3 n Fb g r src a nn :
 let ka:=S (S n)+2 in
 i0K ka+a=7 -> a<=1 -> fitsK ka nn -> a+4<=nn ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 irr_started n Fb g r src ->
 exists e b Y Hh,
 let z:=lin3e218_return.depth n in let V:=contactV n e b Y in
 let m:=count0 z V (contactB n e b Y) in
 ((0<=V)%Z /\ (Z.of_nat m<=110*p4 z)%Z /\ (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z /\
  (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) /\
  (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z) /\
 exists c, src -[tm]->+ c /\ (3*p4 z<=Z.of_nat m)%Z /\
 slot n true 4 0 (Returned m) (Lres (S n) Fb) (frozen0 z (residue0 z V Hh) r) c.
Proof.
 intros ka I A F N Room (x & y & V & u & c & v & Yb & X & W & U & Bc & C4 & (Lo & Hi) & Run).
 fold ka in Yb,X,U,Bc,Lo,Hi,Run.
 assert (H:3<=ka) by (unfold ka;lia). assert (J:6<=i0K ka) by lia.
 set (p:=P0K ka) in *.
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (tsize p))
     ltac:(unfold baseE,tsize,p;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 destruct (early_descent ka 5 v H J Fund)
   as (j & s & b & Bj & Cj & (S1 & S1b) & (Eb & Lb) & T).
 pose proof (left_ceiling ka 5 j v H J Cj) as Ceil.
 assert (Bb:(Z.of_nat b<=3*p4 (S (tsize p)))%Z) by (fold ka p;lia).
 pose proof (proj1 (early_bounds ka 5 j H J Bj)) as L. rewrite <-S1 in L.
 destruct (next_base ka nn a s H F ltac:(lia) L) as ((U1 & _) & Next).
 rewrite S1 in U1. rewrite I in Next.
 destruct (one_paid ka nn 5 a j s H J (eq_sym I) F ltac:(lia) Bj Cj S1 U1)
   as (e & G & (Lo1 & _) & _ & Fresh).
 pose proof (PZ ka H) as Pg. pose proof (lZ ka H) as Lg.
 assert (Se:short_space (PK ka) e).
 { pose proof (four_pos (P0K ka)).
   split;[unfold PK;lia|]. split;[lia|]. rewrite G. exact (credit_bound _ _ _ _ _ H J Bj F N). }
 destruct (irr_rear3 n g x y V u c r ltac:(fold ka;lia) Yb X W U C4 Room)
   as (Y & Hh & (Y0 & Y1) & Sl & Sl2 & Rear & Hg).
 fold ka in Y0,Y1.
 set (X0:=Z.to_N (tok1 ka (i0K ka+a))).
 set (l:=from_index (S n) Fb 9).
 assert (Bs:(p4 (S (PK ka))+12*Z.of_nat (sizeE (PK ka))<=Z.of_nat b<=3*p4 (S (countT ka)))%Z).
 { split;[|exact Bb].
   replace (baseE ka) with (S (PK ka)) in Lb by (unfold baseE,PK;lia).
   pose proof (lin3e38_lvk.p4_lin (S (PK ka)) ltac:(unfold PK;lia)) as Lin.
   rewrite <-p4_eq in Lin. unfold sizeE,tailSize. lia. }
 destruct (short_contact n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as ((Res & _) & Cont).
 fold ka in Cont.
 set (m:=count0 (lin3e218_return.depth n) (contactV n e b Y) (contactB n e b Y)).
 assert (M:(3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z).
 { destruct (contact_floor ka e b H Se ltac:(clear - Bs ka;lia)) as (_ & Fl).
   pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
   unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
   change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
   assert (K5:5<=lin3e218_return.depth n) by (unfold lin3e218_return.depth,lin3e203_parent.sizeV;lia).
   pose proof (lin3e38_lvk.p4_lin _ K5) as Up. rewrite <-p4_eq in Up.
   unfold m,count0,bias,normal,width0. cbn [baseF tlen tc length]. clear - Gn K5 Up;lia. }
 exists e,b,Y,Hh. cbv zeta. fold m. split.
 { pose proof (contact_value n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as Vp.
   split;[exact Vp|]. split;[|split;[exact Res|split;[exact Sl2|]]].
   - exact (contact_count n e b Y Se (proj2 Bs) Y1 Vp).
   - destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
     pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
     unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
     change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
     pose proof (lin3e213_contact.base_range (width0 (lin3e218_return.depth n))) as Br.
     pose proof (four_pos (lin3e218_return.depth n)) as P4.
     unfold residue0,free0. clear - Gn Br P4 Hg. lia. }
 exists (contactOut n e b Y l X0 Hh r).
 split.
 - eapply progress_trans;[exact Run|].
   rewrite take_pair by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));(clear - H0;lia)).
   eapply progress_trans;[exact (T _ _)|].
   rewrite seven_pair.
   eapply progress_trans;[exact (Next _ _)|].
   pose proof (Fresh l (lin3e197_span.behind (baseE ka) b (mk6 *> irrBack n g x y V u c r))) as Q.
   unfold freshAt in Q.
   eapply evstep_progress_trans;[exact Q|].
   rewrite Rear.
   replace (baseE ka) with (S (PK ka)) by (unfold baseE,PK;lia).
   unfold near in Cont. unfold btoks in Cont. cbn [flat_map app] in Cont.
   unfold X0 in Cont. rewrite Z_N_nat in Cont. exact Cont.
 - split;[exact M|].
   assert (C9:9<=cntA (S n) false /\ cntA (S n) true=cntA (S n) false-1)
     by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));(clear - H0;lia)).
   unfold slot. change (level n) with ka.
   assert (Pb:pairBase ka true 4=a) by (unfold pairBase,firstIndex,origin;lia).
   rewrite Pb.
   split;[unfold firstIndex,origin;(clear - C9 I Pb ka;lia)|]. split;[lia|].
   split;[split;[|intros j0 B0;(clear - B0 ka;lia)]|split].
   + pose proof (lin3e115_e2.tok1_ge ka nn H F a ltac:(lia)). unfold i4K. clear - C9 H0 ka;lia.
   + exact (train_funds n m M).
   + unfold walking,contactOut,returned0,restAt,l,from_index,firstIndex,origin,i4K.
     replace (cntA (S n) true-2*4) with (cntA (S n) false-9) by (clear - C9;lia).
     reflexivity.
Qed.
End lin3h21_exact.

Module lin3i26_open.
Import Individual62 lin3e38_lvl lin3e39_inst lin3e39_sz lin3e92_crossz lin3e221_next lin3e38_sz lin3e224_cross lin3e38_fin lin3e225_packet
 lin3e354_return lin3r_rules lin3t_round lin3k_phi lin3e96_ind lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e17_val lin3e17_law
 lin3e190_merge lin3d0_closure lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e202_path lin3e216_room lin3e226_descent lin3e361_end
 lin3e213_contact lin3e38_lvk lin3e213_train lin3e36_res lin3e209_supply lin3e203_ret lin3e36_resK lin3e213_pair lin3e115_entry lin3e83_law
 lin3e203_parent lin3e201_apply lin3e201_law lin3e216_five lin3e218_space lin3e218_limit lin3e218_zero lin3e218_return lin3e360_range lin3e361_train
 lin3e480_early lin3e360_pair lin3e360_gap lin3e365_bound lin3e137_cnt lin3e219_value lin3e221_blocks lin3e221_loop lin3e368_origin lin3e92_inv
 lin3e227_relay lin3e370_prime lin3h04_relay lin3h05_value lin3e224_merge lin3e225_path lin3e225_born lin3e225_resume lin3e226_space lin3e231_rear
 lin3e25_body lin3e20_zone lin3h05_relay lin3e354_exit lin3e354_rear lin3e35_kap lin3e9_inv lin3e532_budget lin3e93_sweep lin3h07_width lin3h21_exact
 lin3h21_width lin3h04_contact lin3h04_return lin3h03_start lin3h03_near lin3e483_back lin3e484_both lin3e483_uniform lin3e354_birth lin3e499_contact
 lin3e498_band lin3e494_front lin3e494_place lin3e502_tower lin3e231_size lin3e225_short lin3e225_contact lin3e360_open lin3e228_loop lin3e493_land
 lin3e223_return lin3e223_cycle lin3e224_class lin3e221_place lin3e223_place lin3i26_chain lin3i26_tests.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma incoming_limit_band ka d y :
 (3<=ka)%nat -> highBand ka d -> (Z.of_nat y<=120*p4 (qHigh ka))%Z ->
 (Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka))%Z.
Proof.
 intros K (_ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (A_big _ R) as P.
 pose proof (lvk2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
Qed.
Lemma stop_limit_band n d y A t c :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 highBand ka d -> (Z.of_nat y<=120*p4 (lin3e218_return.depth n))%Z ->
 collisionData q (upperDebt ka d y) (upperMass ka d y) p A t c ->
 (Z.of_nat (3+t)<=256*p4 q+3)%Z.
Proof.
 intros ka q p H Y C.
 pose proof (counter_stop _ _ _ _ _ _ _ C) as T.
 pose proof (exit_scale n) as (_ & E & _). fold ka q p in E.
 pose proof (compare_p4 (lin3e218_return.depth n) q ltac:(unfold p,childP in E;lia)).
 pose proof (incoming_limit_band ka d y ltac:(unfold ka,level;lia) H ltac:(fold q;lia)) as Z0.
 fold q in Z0. lia.
Qed.
Lemma incoming_mod3 ka d y :
 (3<=ka)%nat -> (d mod 4=3)%Z -> highBand ka d ->
 (Z.of_nat (upperMass ka d y) mod 4=(Z.of_nat y+2) mod 4)%Z.
Proof.
 intros K M H.
 assert (A:(0<=d)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 H)).
 pose proof (OGPE_R _ (regP2 ka K)) as O. fold (upperP ka) in O.
 assert (D:(Z.of_nat (upperP ka) mod 4=0)%Z) by
  (change (Z.of_nat (PL ka 1) mod 4=0)%Z;destruct (PL_mod4 ka 0);lia).
 unfold upperMass. cbv zeta. rewrite Z2Nat.id by lia. lia.
Qed.
Theorem high_width_band n d y rho m l Xs X g r :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in let L:=highLeft l Xs X in
 highBand ka d -> highPaid ka d rho m ->
 (p4 (lin3e218_return.depth n)<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 (lin3e218_return.depth n))%Z ->
 (196*p4 (lin3e218_return.depth n)<=Z.of_nat g)%Z ->
 ready q D B /\ (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 exists A t c W h,
 collisionData q D B p A t c /\ length W=S q /\
 (Ew W=4*value q D+4)%Z /\ Z.of_nat h=(Z.of_nat g-chargeChild p c)%Z /\
 3+t+rl (enc (2::dg W))=B+6 /\
 highState ka l Xs X y (obstruction p g r) rho m -[tm]->+ childAt p A t (g-c) L r /\
 childAt p A t (g-c) L r -[tm]->+ highReturn p L (3+t) W h r.
Proof.
 intros ka q p D B L U O (Y & T) G.
 pose proof (gap_for_stop n y Y) as A0. fold ka q in A0.
 destruct (contact_band ka (lin3e218_return.depth n) d y rho m l Xs X (obstruction p g r)
   ltac:(unfold ka,level;lia) (far_scales n) U O ltac:(lia) T) as (R & E & _).
 split;[exact E|]. split;[exact R|]. fold ka q D in R.
 assert (Q:5<=q) by (unfold q,qHigh,upperP,Pnx;lia).
 assert (P:2<=p) by (unfold p,childP,lin3e218_return.depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ Q) as Z0. rewrite <-p4_eq in Z0.
 pose proof (base_range q) as Z1.
 assert (V:(12*Z.of_nat q<=value q D)%Z) by (unfold value;clear - R Z0 Z1;lia).
 destruct (high_values ka d y rho m O ltac:(lia)) as (J & K & M).
 destruct (birth_free q D B p rho (N.to_nat m) (y-4)
    ltac:(lia) ltac:(lia) ltac:(lia) V J K M) as (A & t & c & C & Path).
 destruct (funded n g G) as (G0 & F).
 destruct (returned_width q D B p A t c g P ltac:(lia) C F) as (W & h & W0 & W1 & W2 & Width & Ret).
 exists A,t,c,W,h.
 exact (conj C (conj W0 (conj W1 (conj W2 (conj Width (conj (Path L g r G0) (Ret L r))))))).
Qed.
Theorem early_exact3 n Fb g r src :
 let ka:=S (S n)+2 in
 8<=i0K ka ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 irr_started n Fb g r src ->
 exists e b Y Hh,
 let z:=lin3e218_return.depth n in let V:=contactV n e b Y in
 let m:=count0 z V (contactB n e b Y) in
 ((0<=V)%Z /\ (Z.of_nat m<=110*p4 z)%Z /\ (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z /\
  (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) /\
  (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z) /\
 (3*p4 z<=Z.of_nat m)%Z /\
 src -[tm]->+ contactOut n e b Y (from_index (S n) Fb 9) (Z.to_N (lin3e484_both.amount ka 7)) Hh r.
Proof.
 intros ka J8 Room (x & y & V & u & c & v & Yb & X & W & U & Bc & C4 & (Lo & Hi) & Run).
 fold ka in Yb,X,U,Bc,Lo,Hi,Run.
 assert (H:3<=ka) by (unfold ka;lia). assert (J:6<=i0K ka) by lia.
 set (p:=P0K ka) in *.
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (tsize p))
     ltac:(unfold baseE,tsize,p;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 destruct (early_descent ka 5 v H J Fund)
   as (j & s & b & Bj & Cj & (S1 & S1b) & (Eb & Lb) & T).
 pose proof (left_ceiling ka 5 j v H J Cj) as Ceil.
 assert (Bb:(Z.of_nat b<=3*p4 (S (tsize p)))%Z) by (fold ka p;lia).
 pose proof (proj1 (early_bounds ka 5 j H J Bj)) as L. rewrite <-S1 in L.
 destruct (retreat ka 5 j s H ltac:(lia) Bj S1 L)
   as (j2 & e & t & Bj2 & Cj2 & _ & Et & _ & Se & Path).
 pose proof (PZ ka H) as Pg. pose proof (lZ ka H) as Lg.
 destruct (irr_rear3 n g x y V u c r ltac:(fold ka;(clear - J ka;lia)) Yb X W U C4 Room)
   as (Y & Hh & (Y0 & Y1) & Sl & Sl2 & Rear & Hg).
 fold ka in Y0,Y1.
 assert (I7:N.of_nat t=Z.to_N (lin3e484_both.amount ka 7)).
 { rewrite (proj1 (pre_amount ka 7 H ltac:(lia))).
   rewrite (birth_round (P0K ka) _ ltac:(clear - Lg Pg ka;lia) Bj2) in Et.
   change (5+2) with 7 in Et.
   change (Z.of_nat t=early_amount ka 7) in Et. rewrite <-Et. lia. }
 set (X0:=N.of_nat t).
 set (l:=from_index (S n) Fb 9).
 assert (Bs:(p4 (S (PK ka))+12*Z.of_nat (sizeE (PK ka))<=Z.of_nat b<=3*p4 (S (countT ka)))%Z).
 { split;[|exact Bb].
   replace (baseE ka) with (S (PK ka)) in Lb by (unfold baseE,PK;lia).
   pose proof (lin3e38_lvk.p4_lin (S (PK ka)) ltac:(unfold PK;lia)) as Lin.
   rewrite <-p4_eq in Lin. unfold sizeE,tailSize. lia. }
 destruct (short_contact n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as ((Res & _) & Cont).
 fold ka in Cont.
 set (m:=count0 (lin3e218_return.depth n) (contactV n e b Y) (contactB n e b Y)).
 assert (M:(3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z).
 { destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
   pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
   unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
   change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
   assert (K5:5<=lin3e218_return.depth n) by (unfold lin3e218_return.depth,lin3e203_parent.sizeV;lia).
   pose proof (lin3e38_lvk.p4_lin _ K5) as Up. rewrite <-p4_eq in Up.
   unfold m,count0,bias,normal,width0. cbn [baseF tlen tc length]. lia. }
 exists e,b,Y,Hh. cbv zeta. fold m. split.
 { pose proof (contact_value n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as Vp.
   split;[exact Vp|]. split;[|split;[exact Res|split;[exact Sl2|]]].
   - exact (contact_count n e b Y Se (proj2 Bs) Y1 Vp).
   - destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
     pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
     unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
     change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
     pose proof (lin3e213_contact.base_range (width0 (lin3e218_return.depth n))) as Br.
     pose proof (four_pos (lin3e218_return.depth n)) as P4.
     unfold residue0,free0. clear - Gn Br P4 Hg. lia. }
 split;[exact M|]. rewrite <-I7. fold X0.
 eapply progress_trans;[exact Run|].
 rewrite take_pair by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));(clear - H0; lia)).
 eapply progress_trans;[exact (T _ _)|].
 rewrite seven_pair.
 eapply progress_trans;[exact (Path l b _)|].
 rewrite Rear.
 unfold btoks in Cont. cbn [flat_map app] in Cont. unfold X0 in Cont. rewrite Nat2N.id in Cont. exact Cont.
Qed.
Lemma small_rem_exp ka i :
 (3<=ka)%nat -> lin3e92_inv.expOK i 2 -> (capK ka<=tokJ ka i 2)%Z ->
 (remT ka i 2<=8*p4 (PK ka))%Z.
Proof.
 intros K V C. destruct (remT_range ka K i 2 ltac:(lia) V C) as (_ & L & _).
 pose proof (lin3e38_sz.regP ka K) as R. rewrite (lin3e38_sz.AP_R _ R) in L.
 pose proof (lin3e38_sz.L_A _ R). rewrite p4_eq. lia.
Qed.
Lemma placed_cap_exp n m :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 (Z.of_nat m<=110*p4 z)%Z -> (remT ka 9 2<=8*p4 (PK ka))%Z ->
 (Z.of_nat (gapAfter ka 9 0 m)<=120*p4 z)%Z.
Proof.
 intros ka z M R. assert (K:3<=ka) by (unfold ka;lia).
 pose proof (compare_p4 (S (S (S (PK ka)))) z
   ltac:(unfold z,lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as Cp.
 rewrite !fourS in Cp.
 pose proof (four_pos (PK ka)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U. rewrite <-p4_eq,fourS in U.
 pose proof (PZ ka K) as Pz. pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)) as Lin. rewrite <-p4_eq in Lin.
 pose proof (KR_K ka K) as Kr.
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Lemma peel_open n Fb :
 from_index (S n) Fb 9 = openStack (level n) (from_index (S n) Fb 25).
Proof.
 unfold from_index.
 replace (cntA (S n) false-9) with (16+(cntA (S n) false-25))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
Theorem open_from_contact n Fb g r src e b Y Hh :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 let V:=contactV n e b Y in let m:=count0 z V (contactB n e b Y) in
 8<=ka<=17 -> lin3e25_body.Fin r -> lin3e218_space.ample (exitSize n) g ->
 (0<=V)%Z -> (Z.of_nat m<=110*p4 z)%Z -> (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z ->
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) ->
 (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z -> (3*p4 z<=Z.of_nat m)%Z ->
 src -[tm]->+ lin3e494_place.returned ka 7 0 (from_index (S n) Fb 9) m (frozen0 z (residue0 z V Hh) r) ->
 irr_tagged3 n Fb g r src.
Proof.
 intros ka z0 V0 m0 (K8 & K17) Rf Big Vp Mup Res Sl2 Up M Run.
 subst m0 V0 z0.
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (exit_scale n) as (_ & _ & Es).
 set (z:=lin3e218_return.depth n) in *.
 set (V:=contactV n e b Y) in *.
 set (m:=count0 z V (contactB n e b Y)) in *.
 set (G:=residue0 z V Hh) in *.
 set (R:=frozen0 z G r) in *.
 destruct (open_tests ka ltac:(lia)) as (T1 & T2 & _ & R4).
 pose proof (proj2 (window17 ka ltac:(lia)) K17) as W17.
 pose proof (window_checks ka 17 2 2 K W17) as C.
 destruct (C 0 ltac:(lia)) as (G1 & _). destruct (C 1 ltac:(lia)) as (G2 & _).
 change (17+8*0) with 17 in G1. change (2+2*0) with 2 in G1.
 change (17+8*1) with 25 in G2. change (2+2*1) with 4 in G2.
 destruct (early_data ka 9 2 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & [A0 _] & Cap9 & _).
 assert (Rm:(0<=remT ka 9 2)%Z) by lia.
 pose proof (lin3h04_relay.placed_gap n 9 m M Rm) as Wb. fold ka z in Wb.
 pose proof (placed_cap_exp n m Mup
   (small_rem_exp ka 9 K ltac:(unfold lin3e92_inv.expOK;lia) Cap9)) as Wcap. fold ka z in Wcap.
 set (l:=from_index (S n) Fb 25).
 assert (Z1:S (S (sizeM ka))<=z)
   by (unfold z,lin3e218_return.depth,lin3e216_five.height,lin3e203_parent.sizeV,sizeM,PEof,ka;lia).
 destruct (open_chain ka m l R z 6 6 (openH ka) ltac:(clear - K8 ka;lia) Z1 (deep_upper n)
   (train_funds n m M) Wb (open_width ka 6 ltac:(clear - K8 ka;lia) ltac:(clear;lia)) T1
   (open_width ka 6 ltac:(clear - K8 ka;lia) ltac:(clear;lia)) T2 (open_height ka ltac:(clear - K8 ka;lia)) (open_window ka ltac:(clear - K17 K8 ka;lia)))
   as (s & x & u & v & rho & aa & C1 & C2 & (Ylo & Yeq) & YW & Bd & Z0 & Resid & Chain).
 cbv zeta in C1,C2,Ylo,Yeq,YW,Bd,Z0,Resid,Chain.
 set (y:=upperRemainder ka s (cycleRear ka 9 0 (gapAfter ka 9 0 m))) in *.
 set (dd:=balanced ka (remT ka 9 2)) in *.
 assert (Yup:(Z.of_nat y<=120*p4 z)%Z) by lia.
 assert (M4:(dd mod 4=3)%Z).
 { pose proof (Resid 1 ltac:(pose proof (open_width ka 6 ltac:((clear - K8 ka; lia)) ltac:(clear;lia));(clear - H K8 ka;lia))) as Q.
   rewrite R4 in Q. exact Q. }
 destruct (high_width_band n dd y rho aa l (stripe ka 23 4) (bigToken u v) G r Bd Z0 (conj Ylo Yup) Res)
   as (Rdy & Dd & A1 & t & cost & Wd & h & J & Len & Vv & Gh & Width & Run4 & Ret).
 assert (C4:cost<=4) by (destruct J as (? & ? & ? & ? & _ & _ & C4 & _);exact C4).
 pose proof (exit_funds2 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;lia) Big) C4 Gh) as Funds.
 pose proof (stop_limit_band n _ _ _ _ _ Bd Yup J) as Z9.
 destruct (exit_width n _ Wd h Dd Len Vv ltac:(clear - Funds;lia)
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
   as (y2 & b2 & End & Token & Price & Bound & Sum).
 match type of Price with (_=_-?cc)%Z => assert (Cost:(cc<=16*p4 (exitSize n))%Z) end.
 { pose proof (four_pos (exitSize n)) as P4.
   destruct (exit_width n _ Wd (Z.to_nat (32*p4 (exitSize n))) Dd Len Vv ltac:((clear - P4; lia))
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
    as (y3 & b3 & _ & _ & Pr3 & Bd3 & _). (clear - Bd3 P4 Pr3 dd y; lia). }
 pose proof (exit_funds3 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;(clear - Es; lia)) Big) C4 Gh) as Funds3.
 assert (I12:i0K ka+3<=2*12).
 { unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(clear;lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(clear;lia)). (clear - H K17 ka; lia). }
 assert (F2:fitsK ka (basePair ka 12+10)).
 { destruct W17 as (_ & _ & B17). unfold fitsK,basePair,PbK.
   unfold lin3e224_margin.margin,lin3e221_next.smallIndex,pK in B17. (clear - B17 I12 ka; lia). }
 assert (CN:25<=cntA (S n) false /\ cntA (S n) true=cntA (S n) false-1)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));(clear - H K8 ka; lia)).
 assert (SB:stripe ka 23 4=blocks ka 23 4).
 { eapply stripe_blocks;[exact K|(clear - I12 ka; lia)|exact F2|unfold basePair;(clear - CN I12 ka; lia)]. }
 assert (LE:l=pending (level n) (cntA (S n) true) 12 (Lres (S n) Fb)).
 { unfold l,pending,from_index. replace (cntA (S n) true-2*12) with (cntA (S n) false-25) by (clear - CN; lia).
   reflexivity. }
 destruct (lin3e231_rear.start_exact n (cntA (S n) true) 12 17 2 _ (Lres (S n) Fb) b2 y2 r u v
   ltac:(change (level n) with ka;exact I12) eq_refl
   ltac:(pose proof (kL_ge (S n));unfold fourMore,cntA;destruct (Nat.even (S n));(clear - CN H K8 ka; lia)) F2 (le_n _)
   G1 G2 C2 (proj1 Token) Rf) as (Rt & mid & dst2 & w2 & Tl & _ & P1 & P2 & Rel).
 change (17+6) with 23 in P1. change (twoExtra 2) with 4 in P1.
 rewrite <-LE in P1. change (level n) with ka in P1. rewrite <-SB in P1.
 exists y2,b2,Rt,dst2. exists e. exists b,Y,Hh,s. cbv zeta. fold z V m. change (level n) with ka.
 unfold remainderAt. fold y.
 split;[exact Token|]. split;[exact Bound|]. split.
 { pose proof (lin3e226_descent.train_floor _ _ _ (parent_range n _ Dd)) as Tf.
   pose proof (charge_floor (childP n) cost ltac:(destruct (exit_scale n) as (P1' & _);unfold childP in *;(clear - P1'; lia))) as Cf.
   pose proof (four_pos (S (exitSize n))) as P4.
   unfold lin3e226_descent.exitCost in Price. fold G in Up. clear - Tf Cf P4 Price Gh Up. lia. }
 split.
 { pose proof (incoming_mod3 ka dd y K M4 Bd) as Mass.
   assert (Pos:0<G) by (pose proof (four_pos z);(clear - CN G H Mass Res Ylo Yup dd ka y z; lia)).
   destruct J as (? & ? & ? & ? & _ & Born & _).
   pose proof (after_fee z V Hh cost h Born Pos Gh) as Gap.
   rewrite Width in Sum. change (level n) with ka in *. clearbody y. clear - Sum Mass Gap. lia. }
 split.
 { intros res Le0 Am.
   pose proof (Sl2 res ltac:(unfold z,lin3e218_return.depth in Es;(clear - CN Es Le0; lia)) Am) as Sl3.
   pose proof (compare_p4 _ _ Le0) as Cp. pose proof (four_pos (exitSize n)) as P4.
   assert (Pw:(0<=lin3e203_ret.power (exitSize n))%Z) by (unfold lin3e203_ret.power;apply Z.pow_nonneg;(clear; lia)).
   unfold lin3e532_budget.creditAt,lin3e218_space.slack in *. clear - Sl3 Cp P4 Pw Funds3 Cost Price. lia. }
 split;[exact Tl|]. split.
 - eapply progress_trans;[exact Run|].
   rewrite peel_open. change (level n) with ka.
   eapply progress_trans;[exact Chain|].
   eapply progress_trans;[exact Run4|]. eapply progress_trans;[exact Ret|].
   eapply progress_trans;[exact End|]. eapply progress_trans;[exact P1|exact P2].
 - destruct Rel as (a1 & a2 & a3 & a4 & a5 & Ex).
   split;[unfold firstIndex,origin;change (level n) with ka in *;(clear - I12 ka; lia)|].
   split;[exact a2|]. split;[unfold relayIndex,firstIndex,origin;(clear; lia)|].
   exact (conj a4 (conj a5 Ex)).
Qed.
Theorem irr_open n Fb g r src :
 let ka:=S (S n)+2 in
 8<=i0K ka -> ka<=17 -> lin3e25_body.Fin r ->
 lin3e218_space.ample (exitSize n) g ->
 irr_started n Fb g r src -> irr_tagged3 n Fb g r src.
Proof.
 intros ka J8 K17 Rf Big Start.
 assert (K12:12<=ka).
 { unfold i0K in J8. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
 destruct (exit_scale n) as (_ & _ & Es).
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. lia. }
 destruct (early_exact3 n Fb g r src J8 Room Start)
   as (e & b & Y & Hh & (Vp & Mup & Res & Sl2 & Up) & M & Run).
 exact (open_from_contact n Fb g r src e b Y Hh ltac:(fold ka;lia) Rf Big Vp Mup Res Sl2 Up M Run).
Qed.
Theorem irr_open_low n Fb g r src :
 let ka:=S (S n)+2 in
 8<=ka<=11 -> lin3e25_body.Fin r ->
 lin3e218_space.ample (exitSize n) g ->
 irr_started n Fb g r src -> irr_tagged3 n Fb g r src.
Proof.
 intros ka K811 Rf Big Start.
 assert (K:3<=ka) by lia.
 destruct (fits_open ka ltac:(lia)) as (_ & F9).
 assert (I:i0K ka+(7-i0K ka)=7 /\ 7-i0K ka<=1).
 { unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
 destruct I as (I & A).
 destruct (exit_scale n) as (_ & _ & Es).
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. lia. }
 destruct (irr_exact3 n Fb g r src (7-i0K ka) 9 I A F9 ltac:(lia) Room Start)
   as (e & b & Y & Hh & (Vp & Mup & Res & Sl2 & Up) & c & Run & M & S0).
 apply (open_from_contact n Fb g r src e b Y Hh ltac:(fold ka;lia) Rf Big Vp Mup Res Sl2 Up M).
 destruct S0 as (_ & _ & _ & _ & ->). change (level n) with ka in Run.
 assert (C9:9<=cntA (S n) false /\ cntA (S n) true=cntA (S n) false-1)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 assert (Pb:pairBase ka true 4=7-i0K ka) by (unfold pairBase,firstIndex,origin;lia).
 rewrite Pb in Run.
 unfold walking,i4K in Run. rewrite I in Run.
 rewrite <-(stripe_blocks ka 7 0 9 K ltac:(lia) F9 ltac:(lia)) in Run.
 unfold restAt,firstIndex,origin in Run.
 replace (cntA (S n) true-2*4) with (cntA (S n) false-9) in Run by lia.
 exact Run.
Qed.
Theorem open_entry n u Fb gd g r src :
 let ka:=S (S n)+2 in
 Nat.even n=false -> 8<=ka<=17 ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 lin3e201_law.needed (t0 n)<=g -> roomV (t0 n) g ->
 lin3e218_space.ample (exitSize n) g -> lin3e25_body.Fin r ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 irr_tagged3 n Fb g r src.
Proof.
 intros ka Odd K D F Gr Big Rf B.
 pose proof (irr_start n u Fb gd g r src Odd D F Gr B) as Start.
 destruct (le_dec ka 11) as [L|L].
 - exact (irr_open_low n Fb g r src ltac:(fold ka;lia) Rf Big Start).
 - apply (irr_open n Fb g r src);[|fold ka;lia|exact Rf|exact Big|exact Start].
   fold ka. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia.
Qed.
End lin3i26_open.

Module lin3x06_open.
Import Bool lin3e92_crossz List Arith NArith ZArith Lia Individual62 ES_v3 lin3r_rules lin3e96_ind lin3e17_val lin3e72_ind lin3e91_irr lin3e112_cls
 lin3e112_join lin3e202_path lin3e216_room lin3e226_descent lin3e213_train lin3e36_res lin3e203_ret lin3e213_pair lin3e83_law lin3e203_parent
 lin3e201_apply lin3e201_law lin3e216_five lin3e218_space lin3e218_zero lin3e218_return lin3e221_loop lin3e92_inv lin3e370_prime lin3h04_relay
 lin3e225_path lin3e226_space lin3e227_start lin3b2_rle lin3e25_body lin3e20_zone lin3h05_relay lin3e354_exit lin3e354_rear lin3e35_kap
 lin3e532_budget lin3e93_sweep lin3h07_width lin3h04_contact lin3h03_start lin3e498_cross lin3e494_front lin3e494_place lin3e495_res lin3e492_quick
 lin3e225_contact lin3e360_open lin3e493_land lin3e223_return lin3e223_cycle lin3e224_class lin3e221_place lin3e223_place lin3h21_width lin3i26_tests
 lin3i26_chain lin3i26_open ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition widthY ka := if ka =? 22 then ka+8 else if ka =? 23 then ka+10 else ka+9.
Definition youngTest ka :=
 (next_test_at ka 9 2 6 && next_test_at ka 17 4 6 &&
 (let '(a,b):=lin3e498_short.high_test ka 9 0 (widthY ka) in a && b) && (upper_res ka 9 0 1 =? 3)%Z)%bool.
Lemma height26 ka : 20<=ka -> 2*S (widthY ka)<=P0K ka.
Proof.
 intro K. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). unfold pK,widthY in *.
 destruct (ka =? 22);[lia|]. destruct (ka =? 23);lia.
Qed.
Definition irr_taggedY n Fb g r src :=
 let ka:=level n in let z:=lin3e218_return.depth n in
 exists y b Rt dst e b0 Y Hh s,
 let V:=contactV n e b0 Y in let m:=count0 z V (contactB n e b0 Y) in
 let y1:=remainderAt ka 9 0 (gapAfter ka 9 0 m) s in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\ (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(Z.of_nat y1+Z.of_nat Hh) mod 4)%Z /\
 (forall res, exitSize n<=res -> lin3e218_space.ample res g ->
   lin3e532_budget.creditAt res (exitSize n) b) /\
 tailAt n b r=den Rt 0inf /\ src -[tm]->+ dst /\
 lin3h07_young.freeAtT n Fb Rt 0 (zStart ka y) dst.
Lemma tagged_young n Fb g r src : level n<=17 -> irr_tagged3 n Fb g r src -> irr_taggedY n Fb g r src.
Proof.
 intros L (y & b & Rt & dst & e & b0 & Y & Hh & s & A1 & A2 & A3 & A4 & A5 & A6 & A7).
 exists y,b,Rt,dst. exists e. exists b0,Y,Hh,s. cbv zeta in *.
 refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 _)))))).
 unfold lin3h07_young.freeAtT.
 rewrite (proj2 (Nat.ltb_ge _ _) (proj2 (lin3h07_young.correct_dateT (level n) 0) ltac:(lia))). exact A7.
Qed.
End lin3x06_open.
