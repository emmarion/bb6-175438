(* 48 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut
 e116_to_e208_marker e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e210_to_e221_start e213_to_e220_choice
 e213_to_e221_partial e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e549_four e22_to_e55_even
 e232_to_e493_land e234_to_h08_back e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e33_to_e115_p10 e38_to_e579_speed
 e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow e40_to_e108_tow e51_to_e111_item e51_to_e93_frz e74_to_e196_spill e82_to_e90_run e83_to_e89_tokj
 e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e229_trails.
Import lin3e223_cycle lin3e227_relay lin3e228_capacity lin3e38_up lin3e228_free lin3e228_loop lin3e228_two lin3e229_window lin3e229_facts
 lin3e229_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma two_price ka k r s u st : 3<=ka -> lifts ka k -> trainOnly st ->
 let st1:=putL ka r st in let st2:=putL ka s st1 in
 let b:=highLast ka r st in let c:=highLast ka s st1 in let d:=highLast ka u st2 in
 boundedU ka b -> boundedU ka c -> boundedU ka d -> (b<=d)%Z ->
 passesU ka k u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K W T;try contradiction.
 intros st1 st2 b c d B C D L.
 exact (testU ka k b c d _ K W B C D L
    (priced_gap _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C)))).
Qed.
Lemma window_info ka i t j st : 3<=ka -> window ka i t j -> length (rsOf st)<=17*j ->
 gates ka i t /\ fits ka (balanceAt ka i t) st.
Proof.
 intros K W H. pose proof (window_checks _ _ _ _ K W) as C.
 split;[|exact (capacity_guard _ _ _ _ _ K H C)].
 specialize (C 0 (Nat.le_0_l j)). rewrite !Nat.add_0_r in C. exact (proj1 C).
Qed.
Theorem three_trails ka k i t j st :
 3<=ka -> lifts ka k -> trainOnly st -> window ka i t (S (S j)) ->
 2<=j -> S (length (rsOf st))<=17*j ->
 let i1:=nextEight i in let t1:=twoExtra t in
 let i2:=nextEight i1 in let t2:=twoExtra t1 in
 let st1:=advance ka i t st in let st2:=twoTurns ka i t st in
 Aligned ka i t st -> Aligned ka i1 t1 st1 -> Aligned ka i2 t2 st2 ->
 passesU ka k (balanceAt ka i2 t2) st2 /\ fits ka (balanceAt ka i2 t2) st2.
Proof.
 intros K W T A J L i1 t1 i2 t2 st1 st2 P Q R.
 destruct (after_two ka i t st T) as (_ & _ & X & Y & _).
 fold st1 in X. fold st2 in Y.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as B.
 pose proof (window_next _ _ _ _ B J) as C.
 destruct (window_info _ _ _ _ st K A ltac:(lia)) as (G & F).
 destruct (window_info _ _ _ _ st1 K B ltac:(lia)) as (G' & F').
 destruct (window_info _ _ _ _ st2 K C ltac:(lia)) as (_ & F'').
 split;[|exact F''].
 exact (two_price ka k (balanceAt ka i t) (balanceAt ka i1 t1) (balanceAt ka i2 t2) st K W T
  (proj1 (high_last _ _ _ K P F)) (proj1 (high_last _ _ _ K Q F')) (proj1 (high_last _ _ _ K R F''))
  (Z.le_trans _ _ _ (risingU _ _ _ _ _ K P F Q F' (next_value _ _ _ K G) (or_introl X))
    (risingU _ _ _ _ _ K Q F' R F'' (next_value _ _ _ K G') (or_intror (eq_trans Y (f_equal S (eq_sym X))))))).
Qed.
End lin3e229_trails.

Module lin3e236_fresh.
Import lin3e9_unit lin3e221_loop lin3e223_place lin3e226_space lin3e42_fast lin3e34_tr lin3e227_upper lin3e8_arith lin3e38_up lin3e228_free
 lin3e228_two lin3e229_facts lin3e230_cost lin3e230_tight lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition freshL rs y : lst := (rs,N.of_nat (y-2),None,None).
Lemma fresh_step ka d rs y :
 let st:=freshL rs y in let st1:=putL ka d st in
 hasSpace st /\ trainOnly st1 /\ length (rsOf st1)=S (length rs).
Proof.
 intros st st1. split;[exact I|]. split;[exact I|].
 change (length (newLv (KR (upperP ka)) d rs)=S (length rs)).
 unfold newLv. rewrite trR_length, map_length. reflexivity.
Qed.
Local Opaque upperP KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv lin3e224_cross.bigSix lin3e19_cert.debB lin3e19_cert.debc
 lin3e27_law.U16'.
Theorem fresh_price n rs y d r s :
 let ka:=level n in let st:=freshL rs y in let st1:=putL ka d st in
 (p4 (exitSize n)<=Z.of_nat y)%Z ->
 UpPre ka d st -> fits ka d st -> UpPre ka r st1 -> fits ka r st1 ->
 funded ka y (putL ka s (putL ka r st1)).
Proof.
 intros ka st st1 Y H F V W.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (cost_child (upperP ka) (regA_PL ka 1 K)) as (D & U & _).
 pose proof (proj1 (high_last _ _ _ K H F)) as A.
 pose proof (proj1 (high_last _ _ _ K V W)) as B.
 exact (conj D (conj U (frozen_room n y _ _ Y (proj1 (proj2 A)) B))).
Qed.
End lin3e236_fresh.

Module lin3e236_place.
Import lin3r_rules lin3k_phi lin3e12_place lin3e20_asc lin3e221_loop lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e224_rear lin3e42_fast
 lin3e227_relay lin3e38_up lin3e229_facts lin3e229_test lin3e230_cost lin3e230_fire lin3e230_cross lin3e230_loop lin3e34_tr lin3e236_measure
 lin3e12_ret lin3e236_deposit lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition out3 ka h Rt:=trRuns (dtr (front3 ka)) (endRuns (N.of_nat h) Rt).
Definition ret3 ka:=N.of_nat (6*Lp (front3 ka)+2).
Definition placed3 ka N k i t l Rt st z dst:=
 let P:=upperP ka in let d:=balanceAt ka i t in
 exists g gf u x Bs rho m s inc h,
 let a:=deposit s m inc in
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\ measured ka (highLast ka d st) g rho m s inc /\
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (B0of P (M2K ka)<=Z.of_N (a-2))%Z /\
 (p4 z<=3*Z.of_nat h)%Z /\
 (Z.of_nat h=thirdGap P gf-upperCost (front3 ka) s)%Z /\
 dst=Walk (relayLeft ka N k i t l) (a::Bs) (ret3 ka) (out3 ka h Rt).
Theorem place3 n N k i t l Rt st y c w z :
 let ka:=level n in
 front3 ka+5<=z -> (p4 z<=Z.of_nat y)%Z ->
 passesU ka w (balanceAt ka i t) st ->
 MeasuredAt ka N k i t l Rt st y c ->
 exists dst, c -[tm]->+ dst /\ placed3 ka N k i t l Rt st z dst.
Proof.
 intros ka D Y B (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & F & H & ->).
 subst st. set (st:=(rs,bigSix ka,Some g,Some gf)) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (deposit_room n _ _ _ _ _ _ (proj1 F) (proj1 (proj2 B))) as (A & _ & R).
 set (p:=front3 ka) in *. set (G:=Z.to_N (thirdGap (upperP ka) gf)) in *.
 assert (U:(Z.of_nat (N.to_nat G)=thirdGap (upperP ka) gf)%Z) by (unfold G;lia).
 assert (Reg:RegSz p) by exact (proj2 (proj2 (regA_PL ka 1 K))).
 destruct (enough_upper p s (N.to_nat G) z Reg (proj1 (proj1 F)) D ltac:(lia)) as (M & J & P).
 rewrite N2Nat.id in P. rewrite U in J.
 pose proof (end_run (relayLeft ka N k i t l) _ _ _ _ _ _ _ _ _
   (End_place Bs p s (inc+m)%N G _ Rt ltac:(pose proof (proj1 Reg);lia) P) T) as X.
 eexists. split;[exact (proj1 X)|].
 exists g. exists gf,u,x,Bs,rho,m. exists s. exists inc. eexists.
 exact (conj eq_refl (conj C (conj L (conj T (conj F
    (conj A (conj R (conj M (conj J eq_refl))))))))).
Qed.
End lin3e236_place.

Module lin3e236_back.
Import lin3e36_res lin3e20_zone lin3e20_asc lin3e9_unit lin3e221_loop lin3e223_place lin3e223_cycle lin3e224_cross lin3e227_relay lin3e38_up
 lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cost lin3e230_fire lin3e235_gaps lin3e235_link lin3e236_fresh lin3e236_measure lin3e236_deposit
 lin3e236_stack lin3e236_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stored3 ka h Rt :=
 runsZ (front3 ka) [([(ret3 ka-2)%N],Some (N.of_nat h),None)] Rt.
Definition issued ka i t st a h :=
 exists g gf rho m s inc,
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 measured ka (highLast ka (balanceAt ka i t) st) g rho m s inc /\
 a=deposit s m inc /\
 (Z.of_nat h=thirdGap (upperP ka) gf-upperCost (front3 ka) s)%Z.
Theorem placed_resume n N k i t l Rt st z c j :
 let ka:=level n in let d:=balanceAt ka i t in
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 placed3 ka N k i t l Rt st z c ->
 exists a h, (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (p4 z<=3*Z.of_nat h)%Z /\ issued ka i t st a h /\ resumed n N k i t l (stored3 ka h Rt) st a c.
Proof.
 intros ka d I E J W A F (g & gf & u & x & Bs & rho & m & s & inc & h &
   St & C & L & T & Fire & B & P & G & Eq & ->).
 set (a:=deposit s m inc) in *.
 assert (U:ge2 [a]) by (constructor;[unfold a,deposit,bigToken;lia|constructor]).
 assert (R:(2<=ret3 ka)%N) by (unfold ret3;lia).
 exists a,h. split;[exact B|]. split;[exact G|].
 split.
 - exists g. exists gf,rho,m. exists s. exists inc. exact (conj St (conj Fire (conj eq_refl Eq))).
 - exact (stacked_loop n N k i t l st u x Bs a (stored3 ka h Rt) j [a] (ret3 ka)
    (out3 ka h Rt) I E J W A F C L T U R eq_refl P).
Qed.
Definition rebuilt ka d st := removelast (newLv (KR (upperP ka)) d (rsOf st)).
Lemma as_fresh ka d st a :
 refresh ka d (rsOf st) a=freshL (rebuilt ka d st) (N.to_nat a).
Proof.
 unfold refresh, freshL, rebuilt.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N by lia. reflexivity.
Qed.
End lin3e236_back.

Module lin3e236_turns.
Import lin3r_rules lin3e221_loop lin3e223_cycle lin3e226_space lin3e227_relay lin3e38_up lin3e228_free lin3e228_loop lin3e228_two lin3e229_window
 lin3e229_facts lin3e229_test lin3e229_trails lin3e230_tight lin3e236_fresh lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition thrice (f:nat->nat) v:=twice f (f v).
Definition triple ka i t rs y :=
 twoTurns ka (nextEight i) (twoExtra t) (advance ka i t (freshL rs y)).
Definition usable ka i t st :=
 Aligned ka i t st /\ fits ka (balanceAt ka i t) st.
Definition ready4 ka i t rs y :=
 let st:=freshL rs y in let a:=advance ka i t st in
 let b:=advance ka (nextEight i) (twoExtra t) a in
 usable ka i t st /\
 usable ka (nextEight i) (twoExtra t) a /\
 usable ka (twice nextEight i) (twice twoExtra t) b /\
 usable ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y).
Theorem fresh_turns n N k i t l Rt rs y c j w :
 let ka:=level n in let st:=triple ka i t rs y in
 let h:=thrice nextEight i in let f:=thrice twoExtra t in
 let b:=thrice fourMore k in
 (p4 (exitSize n)<=Z.of_nat y)%Z ->
 lifts ka w -> 2*b<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j ->
 Loop n N k i t l Rt (freshL rs y) c ->
 length (rsOf st)=S (S (length rs)) /\
 passesU ka w (balanceAt ka h f) st /\
 fits ka (balanceAt ka h f) st /\ funded ka y st /\
 ready4 ka i t rs y /\
 exists dst, c -[tm]->+ dst /\ Loop n N b h f l Rt st dst.
Proof.
 intros ka st h f b Y W J V A L H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fresh_step ka (balanceAt ka i t) rs y) as (U & T & Z0).
 set (one:=advance ka i t (freshL rs y)).
 change (trainOnly one) in T. change (length (rsOf one)=S (length rs)) in Z0.
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 assert (L0:length (rsOf (freshL rs y))<=17*S (S (S j))) by (change (length rs<=17*S (S (S j)));lia).
 assert (L1:length (rsOf one)<=17*S (S j)) by lia.
 destruct (loop_step n N k i t l Rt _ c _ ltac:(unfold b,thrice,twice,fourMore in J;unfold fourMore;lia)
    V L0 U H) as (mid & c1 & r & _ & P & Q & H1).
 destruct (two_turns n N (fourMore k) (nextEight i) (twoExtra t) l Rt one c1 (S j)
   J V1 ltac:(lia) ltac:(lia) T H1) as (_ & R & c2 & c3 & X & Z1 & H2 & H3).
 destruct (three_trails ka w (nextEight i) (twoExtra t) j one K W T V1 A ltac:(lia)
   (proj1 H1) (proj1 H2) (proj1 H3)) as (B & F).
 split;[exact (eq_trans R (f_equal S Z0))|]. split;[exact B|]. split;[exact F|].
 split.
 - exact (fresh_price n rs y (balanceAt ka i t) (balanceAt ka (nextEight i) (twoExtra t))
      (balanceAt ka (twice nextEight i) (twice twoExtra t)) Y (proj1 H)
      (proj2 (window_info _ _ _ _ _ K V L0)) (proj1 H1) (proj2 (window_info _ _ _ _ _ K V1 L1))).
 - split.
   + destruct (after_two ka (nextEight i) (twoExtra t) one T) as (_ & _ & L2 & _).
     pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
     split;[exact (conj (proj1 H) (proj2 (window_info _ _ _ _ _ K V L0)))|].
     split;[exact (conj (proj1 H1) (proj2 (window_info _ _ _ _ _ K V1 L1)))|].
     split;[exact (conj (proj1 H2) (proj2 (window_info _ _ _ _ _ K V2
       ltac:(rewrite L2;lia))))|exact (conj (proj1 H3) F)].
   + exists c3. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Q)
     (progress_trans _ _ _ _ X Z1)) H3).
Qed.
End lin3e236_turns.

Module lin3e236_push.
Import lin3r_rules lin3e216_room lin3e221_loop lin3e223_cycle lin3e226_space lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e230_fire
 lin3e235_link lin3e236_turns lin3e236_fresh lin3e236_measure lin3e236_deposit lin3e236_place lin3e236_back lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fourth f v := f (thrice f v).
Definition after3 ka i t rs y :=
 rebuilt ka (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) (triple ka i t rs y).
Theorem push_third n N k i t l Rt rs y c j w z :
 let ka:=level n in let rs':=after3 ka i t rs y in
 exitSize n<=z -> front3 ka+5<=z -> (p4 z<=Z.of_nat y)%Z ->
 lifts ka w -> 2*fourth fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j ->
 Loop n N k i t l Rt (freshL rs y) c ->
 length rs'=S (S (length rs)) /\
 exists a h dst, (p4 (third ka)<=2*Z.of_N (a-2))%Z /\ (p4 z<=3*Z.of_nat h)%Z /\
 ready4 ka i t rs y /\
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h /\
 c -[tm]->+ dst /\
 Loop n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t) l
   (stored3 ka h Rt) (freshL rs' (N.to_nat a)) dst.
Proof.
 intros ka rs' S0a D Y W J V A L H.
 destruct (fresh_turns n N k i t l Rt rs y c j w
   (Z.le_trans _ _ _ (compare_p4 _ _ S0a) Y) W
   ltac:(unfold fourth in J;change (2*S (S (S (S (thrice fourMore k))))<=N) in J;lia) V A L H)
   as (Len & Pass & F & G & Ready & top & P & H3).
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
 pose proof (window_next _ _ _ _ V2 A) as V3.
 set (b:=thrice fourMore k) in *. set (u:=thrice nextEight i) in *.
 set (v:=thrice twoExtra t) in *. set (st:=triple ka i t rs y) in *.
 destruct (measured_loop n N b u v l Rt st top y w H3 F Pass G) as (c1 & Q & E).
 destruct (place3 n N b u v l Rt st y c1 w z D Y Pass E) as (c2 & T & M).
 destruct (placed_resume n N b u v l Rt st z c2 j (proj1 (proj2 H3))
   (proj1 (proj2 (proj2 (proj2 H3)))) J V3 (proj1 H3) F M)
   as (a & h & B & K & O & R).
 unfold resumed in R. cbv zeta in R. rewrite as_fresh in R.
 destruct R as (U & _ & mid & dst & w0 & _ & X & Y0 & Z0).
 split;[exact (eq_trans U Len)|]. exists a,h,dst.
 exact (conj B (conj K (conj Ready (conj O (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Q)
   (progress_trans _ _ _ _ T (progress_trans _ _ _ _ X Y0))) Z0))))).
Qed.
End lin3e236_push.

Module lin3e237_cycle.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e34_tr
 lin3e38_k2 lin3e39_link lin3e39_cyc lin3e38_up lin3e223_place lin3e227_upper lin3e227_relay lin3e228_two lin3e229_facts lin3e236_turns lin3e236_push
 lin3e237_value lin3e38_fin lin3e230_cost.
Local Open Scope Z_scope.
Definition trainGap (st:lst) := match st with (_,_,Some g,_)=>g | _=>0%N end.
Definition backGap (st:lst) := match st with (_,_,_,Some g)=>g | _=>0%N end.
Definition give3 ka :=
 let P:=upperP ka in
 EXG lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition cost3 ka :=
 let P:=upperP ka in
 phiG lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P).
Local Opaque lin3e35_kap.PK balanceAt KR lin3e8_arith.gOut lin3e8_arith.trR psi OGc PEc cOv FF CD.
Theorem cycle_values ka i t rs y :
 let st:=triple ka i t rs y in let P:=upperP ka in
 let x:=highLast ka (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st in
 let g:=trainGap st in let gf:=backGap st in let u:=last rs 0 in
 (3<=ka)%nat -> rs<>[] -> ready4 ka i t rs y ->
 last (after3 ka i t rs y) 0=T4G lam2 (kap2K ka) u /\
 forall X b,
 15*(X-6)=yield3 P x g ->
 15*b=price3 P x g-15*phi3 P 0+15*final3 P ->
 15*(X-6)=give3 ka u /\
 15*(thirdGap P gf-b)=15*Z.of_nat (y-2)+cost3 ka u.
Proof.
 intros st P x g gf u K R (((Inv & A) & A0) & (( _ & B) & B0) & ((_ & C) & C0) & ((_ & D) & D0)).
 pose proof (lvk2_K _ K) as L. fold (upperP ka) in L. fold P in L.
 set (a:=balanceAt ka i t).
 set (b:=balanceAt ka (nextEight i) (twoExtra t)).
 set (c:=balanceAt ka (twice nextEight i) (twice twoExtra t)).
 set (d:=balanceAt ka (thrice nextEight i) (thrice twoExtra t)).
 pose proof (lin3e41_cyc.cycG_vals lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ (lin3e40_lvg.LvK_LvG _ _ _ _ _ _ _ _ _ _ L) rs (N.of_nat (y-2)) a b c d Inv R
   A (capSb_ok _ _ _ _ _ A0) B (capSb_ok _ _ _ _ _ B0)
   C (capSb_ok _ _ _ _ _ C0) D (capSb_ok _ _ _ _ _ D0)) as V.
 destruct V as (_ & _ & _ & _ & _ & J & _).
 split;[exact J|]. intros X Z0 E F.
 pose proof (lin3e41_cyc.cycG_newborn lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ (lin3e40_lvg.LvK_LvG _ _ _ _ _ _ _ _ _ _ L) rs (N.of_nat (y-2)) a b c d Inv R
   A (capSb_ok _ _ _ _ _ A0) B (capSb_ok _ _ _ _ _ B0)
   C (capSb_ok _ _ _ _ _ C0) D (capSb_ok _ _ _ _ _ D0) X Z0 E F) as W.
 rewrite nat_N_Z in W. exact W.
Qed.
End lin3e237_cycle.

Module lin3e237_affine.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e38_k2
 lin3e39_link lin3e39_inst lin3e223_place lin3e227_upper lin3e227_relay lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push lin3e237_value
 lin3e237_cycle lin3e39_sz.
Local Open Scope Z_scope.
Definition synced ka :=
 let P:=upperP ka in
 Sh0G lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition signed3 ka u G := 15*G+cost3 ka u.
Definition next3 ka := T4G lam2 (kap2K ka).
Lemma issued_sync ka i t rs y a h :
 let rs':=after3 ka i t rs y in let st:=triple ka i t rs y in
 (3<=ka)%nat -> rs<>[] -> ready4 ka i t rs y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) st a h ->
 (2<=a)%N /\ last rs' 0=next3 ka (last rs 0) /\
 15*(Z.of_N a-6)=give3 ka (last rs 0) /\
 synced ka (last rs' 0) (Z.of_N a-2).
Proof.
 intros rs' st K R H (g & gf & rho & m & s & inc & S0a & M & -> & _).
 destruct (cycle_values _ _ _ _ _ K R H) as (L & U). fold st in U.
 pose proof (measured_data _ _ _ _ _ _ _ M) as (A & B).
 assert (G:trainGap st=g) by (rewrite S0a;reflexivity).
 rewrite G in U.
 pose proof (proj1 (U _ _ A B)) as E.
 split;[unfold deposit,bigToken;lia|]. split;[exact L|]. split;[exact E|].
 unfold rs'. rewrite L. exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.
Local Opaque lin3e35_kap.PK KR lam2 kap2K OGc PEc psi CD FF cOv LpN U16' debc cQ kapN.
Lemma signed_step ka u G X r :
 synced ka u G -> 15*r=signed3 ka u G -> 15*(X-6)=give3 ka u ->
 signed3 ka (next3 ka u) (X-2)=15*(lam3*r+kap3K ka).
Proof.
 intros S0a R H. set (P:=upperP ka) in *.
 pose proof (link_eqG lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (FF_LfG P)) as U.
 rewrite kap3K_eq, kapLv_unf. fold (upperP ka). fold P. unfold tollL, final3, phi3, odd3, pc3 in U.
 exact (eq_sym (U u G r X S0a R H)).
Qed.
End lin3e237_affine.

Module lin3e237_amount.
Import lin3e9_unit lin3e39_link lin3e39_inst lin3e223_place lin3e227_relay lin3e229_facts lin3e230_fire lin3e236_measure lin3e236_turns
 lin3e236_deposit lin3e237_value lin3e237_cycle lin3e237_affine lin3e230_cost.
Local Open Scope Z_scope.
Definition budget3 ka u := (give3 ka u+60+cost3 ka (next3 ka u))/15.
Definition balance3 ka u G := signed3 ka u G/15.
Lemma previous3 ka u a :
 (2<=a)%N -> 15*(Z.of_N a-6)=give3 ka u ->
 balance3 ka (next3 ka u) (Z.of_nat (N.to_nat a-2))=budget3 ka u.
Proof.
 intros L E. unfold balance3,budget3,signed3. rewrite <-E. f_equal. lia.
Qed.
Definition amounts3 ka u G r X :=
 15*r=signed3 ka u G /\ r=balance3 ka u G /\
 15*(X-6)=give3 ka u /\
 synced ka (next3 ka u) (X-2) /\
 (synced ka u G -> balance3 ka (next3 ka u) (X-2)=lam3*r+kap3K ka).
Lemma measure_cycle ka i t rs y g gf rho m s inc :
 let st:=triple ka i t rs y in let P:=upperP ka in
 let x:=highLast ka (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st in
 let G:=Z.to_N (thirdGap P gf) in
 (3<=ka)%nat -> rs<>[] -> ready4 ka i t rs y ->
 trainGap st=g -> backGap st=gf -> Z.of_nat y<=2*thirdGap P gf ->
 measured ka x g rho m s inc ->
 amounts3 ka (last rs 0) (Z.of_nat (y-2)) (Z.of_N G-Z.of_N (bOf (third ka) s))
    (Z.of_N (deposit s m inc)).
Proof.
 intros st P x G K R H A B Y M.
 pose proof (proj2 (cycle_values _ _ _ _ _ K R H)) as U. fold st in U.
 rewrite A,B in U. destruct (measured_data _ _ _ _ _ _ _ M) as (T & D).
 destruct (U _ _ T D) as (E & F).
 assert (W:Z.of_N G=thirdGap P gf) by (unfold G;lia).
 set (u:=last rs 0) in *.
 assert (Z0:15*(Z.of_N G-Z.of_N (bOf (third ka) s))=signed3 ka u (Z.of_nat (y-2))).
 { rewrite W. exact F. }
 split;[exact Z0|]. split.
 - unfold balance3. rewrite <-Z0,Z.mul_comm,Z.div_mul by lia. reflexivity.
 - split;[exact E|]. split.
   + exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ E).
   + intro Sync. unfold balance3. rewrite (signed_step _ _ _ _ _ Sync Z0 E).
     rewrite Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
End lin3e237_amount.

Module lin3e238_poly.
Import lin3e16_child lin3e27_geo lin3e38_k2 lin3e39_link lin3e223_place lin3e227_upper lin3e237_value lin3e237_cycle lin3e237_affine lin3e39_sz.
Local Open Scope Z_scope.
Definition weight3 := 5101691897353455419205012224016385.
Definition linear3 u k :=
 1394137577058638021331204391339426919496613885*u+
 20406767589488497980346791654850573*k.
Definition slope3 a :=
 365464800995110093780927098983457557850227834880000*a^3-
 41793060022660695585263629879170058240*a^2-
 9558566851143244999296128*a+1093078614004.
Lemma delta3 ka u :
 next3 ka u-u=weight3*vL lam2 (kap2K ka) u.
Proof.
 unfold next3,T4G,rcG,scG,reG,vL,muL,lam2,weight3.
 generalize (kap2K ka). intro k. ring.
Qed.
Lemma third_ff P : FF (pc3 P)=1024*(4^Z.of_nat P*4^Z.of_nat P).
Proof.
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (5+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Lemma slope_all k K UK a O E p c D o e b u v :
 let f:=phiG lam2 k K UK (128*a) O E p c D (1024*(a*a)) o e b in
 f v-f u=15*slope3 a*(v-u).
Proof.
 intros f. unfold f,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG,muL,lam2,slope3. ring.
Qed.
Lemma cost_delta ka u v :
 cost3 ka v-cost3 ka u=15*slope3 (4^Z.of_nat (upperP ka))*(v-u).
Proof. unfold cost3. cbv zeta. rewrite third_ff. apply slope_all. Qed.
Lemma cost_sum ka u :
 give3 ka u+cost3 ka u=15*(linear3 u (kap2K ka)+CONL (upperP ka)).
Proof.
 unfold give3,cost3. cbv zeta. set (P:=upperP ka). unfold pc3.
 rewrite (EXphiG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FF_LfG P) u).
 unfold SFG. unfold CONL,tollL,phi3,final3,odd3,pc3.
 f_equal. f_equal.
 generalize (kap2K ka). intro k. unfold linear3,rdG,rcG,rbG,scG,reG,muL,lam2. ring.
Qed.
End lin3e238_poly.

Module lin3e238_formula.
Import lin3e27_geo lin3e38_k2 lin3e223_place lin3e237_cycle lin3e237_affine lin3e237_amount lin3e238_poly lin3e39_sz lin3e42_fast lin3e38_sz
 lin3e35_hcr lin3e37_lean lin3e38_cyc lin3e224_guard lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Lemma cost_const ka :
 (3<=ka)%nat -> let P:=upperP ka in
 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros K P. destruct (regA_PL ka 1 K) as (R & S0a & T).
 pose proof (CON_R P R S0a T) as C.
 assert (D:4^Z.of_nat (S (2*P+4))=4*4^Z.of_nat (S (2*P+3))).
 { replace (2*P+4)%nat with (S (2*P+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S P)), fourS, p4_eq in C. lia.
Qed.
Definition amount3 a p u k :=
 18*p+17-64*a+linear3 u k+slope3 a*(weight3*vL lam2 k u).
Lemma budget_eq ka u : (3<=ka)%nat ->
 let P:=upperP ka in
 budget3 ka u=amount3 (4^Z.of_nat P) (Z.of_nat P) u (kap2K ka).
Proof.
 intros K P. pose proof (cost_delta ka u (next3 ka u)) as D.
 rewrite delta3 in D. fold P in D.
 pose proof (cost_sum ka u) as E. fold P in E.
 pose proof (cost_const ka K) as F. cbv zeta in F. fold P in F.
 unfold budget3. set (x:=amount3 _ _ _ _).
 assert (H:give3 ka u+60+cost3 ka (next3 ka u)=x*15).
 { unfold x,amount3. rewrite <- Z.mul_assoc in D. lia. }
 rewrite H,Z.div_mul by lia. reflexivity.
Qed.
Lemma kap_positive ka : (3<=ka)%nat -> 1<=kap2K ka.
Proof.
 intro K.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka) 0) as H.
 fold (kap2K ka) in H.
 pose proof (compact_con ka K) as F. pose proof (hcr0_K ka K) as R.
 pose proof (regP ka K) as J.
 pose proof (A_big _ J). pose proof (n_A _ J). lia.
Qed.
End lin3e238_formula.

Module lin3e238_bounds.
Import lin3e27_geo lin3e238_poly lin3e238_formula.
Local Open Scope Z_scope.
Lemma slope_bounds a : 1000000<=a ->
 1000000*a^3<=slope3 a*weight3<=2^282*a^3.
Proof.
 intro A. assert (L:a<=a^2) by nia. assert (Q:a^2<=a^3) by nia.
 unfold slope3,weight3. lia.
Qed.
Lemma amount_bounds a p u k :
 1000000<=a -> 0<=p -> 3*p<=a ->
 0<=u -> 1<=k -> 2^300*vL lam2 k u<=a ->
 let r:=amount3 a p u k in
 9*(4*p+8)+111<=r /\ 12*(4*p+8)+16+4*r<=65536*a^4.
Proof.
 intros A P Q U K B r. set (v:=vL lam2 k u) in *.
 assert (V:1<=v) by (unfold v,vL,lam2;lia).
 assert (J:0<=linear3 u k<=a) by (unfold v,vL,lam2 in B;unfold linear3;(clear - A B K U; lia)).
 pose proof (slope_bounds _ A) as S0a.
 assert (L:a<=a^3) by nia. assert (F:a<=a^4) by nia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ v ltac:(lia) (proj2 S0a)) as T.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (a^3) ltac:(lia) B) as Y.
 replace (a^3*(2^300*v)) with (2^300*(a^3*v)) in Y by ring.
 replace (a^3*a) with (a^4) in Y by ring.
 rewrite <- (Z.mul_assoc (2^282)) in T.
 assert (W:slope3 a*weight3<=slope3 a*weight3*v) by (clear - A S0a V v; nia).
 unfold r,amount3. fold v. rewrite Z.mul_assoc with (n:=slope3 a). split;lia.
Qed.
End lin3e238_bounds.

Module lin3e238_small.
Import lin3e20_zone lin3e27_geo lin3e27_cert lin3e38_k2 lin3e35_kap lin3e223_place lin3e227_relay lin3e228_free lin3e228_loop lin3e236_fresh
 lin3e238_formula lin3e238_capacity lin3e38_fin lin3e228_capacity.
Local Open Scope Z_scope.
Definition tiny3 ka u :=
 0<=u /\ 1<=kap2K ka /\ 2^300*vL lam2 (kap2K ka) u<=4^Z.of_nat (upperP ka).
Local Opaque kap2K lin3e224_class.balanced lin3e92_inv.remT capL.
Lemma last_tiny ka i t rs y j :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+length rs<=17*j)%nat ->
 tiny3 ka (last rs 0).
Proof.
 intros K R (((_ & Bounds & Geo & Nonneg) & _) & _ & _ & First0) W L.
 destruct rs as [|h tl];[contradiction|].
 set (k:=kap2K ka) in *. set (u:=last (h::tl) 0) in *.
 set (M:=M2K ka). set (d:=balanceAt ka i t) in *.
 change (d=lam2*h+k) in First0.
 change (GeoL lam2 k (h::tl)) in Geo.
 assert (K0:1<=k) by exact (kap_positive ka K).
 assert (Hu:In u (h::tl)).
 { unfold u. clear. revert h. induction tl as [|a tl IH];intro h;[left;reflexivity|right;exact (IH a)]. }
 assert (P:0<=u).
 { rewrite Forall_forall in Bounds. specialize (Bounds u Hu). unfold lo2K in Bounds. lia. }
 split;[exact P|]. split;[exact K0|].
 assert (Hh:0<=vL lam2 k h) by (inversion Nonneg;assumption).
 pose proof (forward_capacity ka i t j K (window_checks _ _ _ _ K W)) as T.
 cbv zeta in T. fold (balanceAt ka i t) in T. fold d k M in T.
 rewrite (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _) First0) in T.
 assert (H:2<=lam2) by (unfold lam2;lia).
 pose proof (capL_anti lam2 (vL lam2 k M) (lam2*vL lam2 k h) (vL lam2 k h) (17*j)%nat (240+length tl)%nat H
    ltac:(nia) ltac:(cbn [length] in L;lia) T) as F.
 pose proof (shift_capacity _ _ _ _ _ _ H Geo F) as B.
 assert (U:0<=vL lam2 k u) by (unfold vL;nia).
 pose proof (cap_three lam2 _ _ _ ltac:(change (3<=lam2);unfold lam2;lia) U B) as Q.
 apply (room_tiny lam2 _ _ _ M eq_refl P K0);[|exact Q].
 unfold M,M2K,upperP. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
End lin3e238_small.

Module lin3e238_range.
Import lin3k_phi lin3e20_zone lin3e27_geo lin3e38_k2 lin3e39_inst lin3e223_place lin3e237_amount lin3e238_poly lin3e238_formula lin3e238_small
 lin3e238_bounds lin3e38_sz lin3e39_sz lin3e40_l3 lin3e38_lvl lin3e15_ucls lin3e15_inst.
Local Open Scope Z_scope.
Definition lift3 a :=
 20406767589488497980346791654850573+slope3 a*weight3.
Lemma linear_shift a p u k :
 amount3 a p u k=(18*p+17-64*a)+10*u+lift3 a*vL lam2 k u.
Proof.
 unfold amount3,lift3,linear3,vL,lam2. generalize (slope3 a). intro s. ring.
Qed.
Lemma triple_shift ka u : (3<=ka)%nat ->
 let P:=upperP ka in let a:=4^Z.of_nat P in
 budget3 ka u=4+CONL P+10*u+lift3 a*vL lam2 (kap2K ka) u.
Proof.
 intros K P a. unfold a,P. rewrite (budget_eq ka u K), linear_shift, (cost_const ka K).
 reflexivity.
Qed.
Lemma triple_factor ka u : (3<=ka)%nat ->
 let a:=4^Z.of_nat (upperP ka) in
 vL lam3 (kap3K ka) (budget3 ka u)=
 weight3*(10+(lam2-1)*lift3 a)*vL lam2 (kap2K ka) u.
Proof.
 intros K a. set (P:=upperP ka) in *.
 unfold vL at 1. rewrite Z.add_comm,kap3K_eq,lam3_eq,kapLv_form.
 rewrite (triple_shift ka u K). fold (upperP ka) P a.
 generalize (CONL P),(kap2K ka),(lift3 a). intros C k L.
 unfold vL,weight3,muL,lam2. ring.
Qed.
Lemma third_range ka u : (3<=ka)%nat -> tiny3 ka u ->
 lo3K ka<=budget3 ka u<=M3K ka /\ 0<=vL lam3 (kap3K ka) (budget3 ka u).
Proof.
 intros K (U & J & V). set (P:=upperP ka) in *.
 pose proof (regP2 _ K) as R. fold (upperP ka) in R. fold P in R.
 pose proof (A_big _ R) as A. pose proof (n_A _ R) as D.
 pose proof (amount_bounds _ (Z.of_nat P) _ _ A ltac:(lia) ltac:(lia) U J V) as E.
 split.
 - rewrite (budget_eq _ _ K). fold P.
   assert (Y:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
     rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
   unfold lo3K,M3K,RloG. change (PL ka 2) with (Pnx P).
   change (ub (ucz3 lin3k_phi.pA)) with 3%N. rewrite Y.
   unfold Pnx. cbv zeta in E. split;[lia|apply Z.div_le_lower_bound;lia].
 - rewrite (triple_factor ka u K). fold P.
   pose proof (slope_bounds _ A) as S0a. unfold lift3.
   assert (G:0<=slope3 (4^Z.of_nat P)*weight3) by (eapply Z.le_trans;[|exact (proj1 S0a)];apply Z.mul_nonneg_nonneg;[(clear;lia)|apply Z.pow_nonneg;(clear - A P;lia)]).
   apply Z.mul_nonneg_nonneg;unfold weight3,vL,lam2 in *;lia.
Qed.
End lin3e238_range.

Module lin3e238_residue.
Import Znumtheory Zpow_facts lin3e9_inv lin3e27_geo lin3e38_k2 lin3e39_inst lin3e227_relay lin3e228_free lin3e229_last lin3e236_fresh lin3e237_amount
 lin3e238_range lin3e92_inv lin3e83_law lin3e92_crossz lin3e224_class lin3e40_l3 lin3e41_fin.
Local Open Scope Z_scope.
Lemma cancel_digit j n x :
 (2^(16*Z.of_nat n)*mZ j | lam2^Z.of_nat n*x) -> (mZ j | x).
Proof.
 intro H.
 apply (Gauss _ (1042441^Z.of_nat n)).
 2:{ apply rel_prime_Zpower_r;[lia|]. unfold mZ. apply rel_prime_sym.
   apply rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 - destruct H as (z & H). exists z.
   change lam2 with (2^16*1042441) in H.
   rewrite Z.pow_mul_l,<-Z.pow_mul_r in H by lia.
   apply (Z.mul_reg_l _ _ (2^(16*Z.of_nat n)));[apply Z.pow_nonzero;lia|].
   rewrite !Z.mul_assoc. rewrite H. ring.
Qed.
Lemma deep_class ka i t rs y j :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 16*Z.of_nat (length rs)+2*Z.of_nat j+2<=4*Z.of_nat i-6-8*Z.of_nat t ->
 (mZ j | vL lam2 (kap2K ka) (last rs 0)).
Proof.
 intros K R (((_ & _ & G & _) & _) & _ & _ & F) H.
 destruct rs as [|h tl];[contradiction|].
 change (GeoL lam2 (kap2K ka) (h::tl)) in G.
 change (balanceAt ka i t=lam2*h+kap2K ka) in F.
 apply (cancel_digit j (length (h::tl))).
 cbn [length] in H |- *.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 rewrite <-Z.mul_assoc,(geo_last _ _ _ _ G).
 rewrite (Z.mul_comm (muL lam2^Z.of_nat (length tl)) (vL lam2 (kap2K ka) h)), (Z.mul_assoc lam2), (Z.mul_comm _ (muL lam2^Z.of_nat (length tl))),<- (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _) F).
 apply Z.divide_mul_r. unfold balanceAt. rewrite factor_balance.
 rewrite (vv_tok ka K) by (unfold expOK;lia).
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r.
 rewrite mZ_2,<-Z.pow_add_r by lia.
 match goal with |- (2^?a | 2^?b) => exists (2^(b-a)); rewrite <- Z.pow_add_r by lia; f_equal;lia end.
Qed.
Lemma third_class ka u : (3<=ka)%nat ->
 (mZ (ka+7) | vL lam2 (kap2K ka) u) ->
 budget3 ka u mod mZ (ka+7)=c3h ka.
Proof.
 intros K H.
 pose proof (hres3_c ka (ka+7)%nat K ltac:(pose proof (Hj9 _ K);lia)) as E.
 pose proof (mZ_pos (ka+7)) as M.
 apply Z.mod_divide in E;[|lia]. unfold c3h.
 apply div_mod_eq;[exact M| |unfold c3K;apply Z.mod_mod;lia].
 apply (Gauss _ (lam3-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
   apply Zgcd_1_rel_prime. reflexivity. }
 - replace ((lam3-1)*(budget3 ka u-c3K ka (ka+7))) with
    (vL lam3 (kap3K ka) (budget3 ka u)-(kap3K ka+(lam3-1)*c3K ka (ka+7)))
      by (unfold vL;generalize (kap3K ka),(budget3 ka u),(c3K ka (ka+7)),lam3;intros;ring).
   apply Z.divide_sub_r;[|exact E]. rewrite (triple_factor ka u K).
   apply Z.divide_mul_r. exact H.
Qed.
End lin3e238_residue.

Module lin3e238_guard.
Import lin3e27_geo lin3e34_tr lin3e39_inst lin3e228_free lin3e228_loop lin3e236_fresh lin3e237_amount lin3e238_small lin3e238_range lin3e238_residue
 lin3e40_l3.
Local Open Scope Z_scope.
Definition allows3 ka r :=
 First (ka+7) (c3h ka) lam3 (kap3K ka) (lo3K ka) r [] /\
 capS lam3 (kap3K ka) (M3K ka) r [].
Theorem guard3 ka i t rs y j :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+length rs<=17*j)%nat ->
 16*Z.of_nat (length rs)+2*Z.of_nat (ka+7)+2<=4*Z.of_nat i-6-8*Z.of_nat t ->
 allows3 ka (budget3 ka (last rs 0)).
Proof.
 intros K R A W L E.
 destruct (third_range ka _ K (last_tiny ka i t rs y j K R A W L)) as ((B & D) & V).
 pose proof (third_class ka _ K (deep_class ka i t rs y _ K R A E)) as C.
 split;[exact (conj C (conj B V))|].
 unfold capS. cbn [length]. change (Z.of_nat 0) with 0.
 rewrite !Z.pow_0_r,!Z.mul_1_l. apply (vL_mono' lam3 lam3_ge). exact D.
Qed.
End lin3e238_guard.

Module lin3e238_cross.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e27_inv lin3e223_place
 lin3e236_deposit lin3e236_place lin3e238_guard lin3e40_cross lin3e40_lvg lin3e40_l3 lin3e38_lvl lin3e15_inst lin3e15_ucls.
Local Open Scope Z_scope.
Definition topSix ka := (6*lin3e0_fastphi.LpF (front3 ka))%N.
Definition even4 ka:=(2*S (front3 ka)+2)%nat.
Definition charge4 ka r :=
 let P:=front3 ka in 128*4^Z.of_nat P*r+PEc (S P) (KR P) true.
Definition merged4 ka r rho m :=
 let P:=front3 ka in
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true /\
 psi (FE (even4 ka) tE) rho=charge4 ka r.
Lemma six3 ka : (ret3 ka-2)%N=topSix ka.
Proof.
 unfold ret3,topSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Theorem cross3 ka r s n G :
 let P:=front3 ka in let L:=topSix ka in let cl:=ucz3 lin3k_phi.pA in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 allows3 ka r ->
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (even4 ka,rho,m) /\
 merged4 ka r rho m.
Proof.
 intros P L cl K T E (F & Cap).
 pose proof (lvg3_K _ K) as H. change (PL ka 2) with P in H.
 pose proof H as U.
 destruct H as (HP & _ & (Hok & Hr & He) & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ U [] r L
   (TrGL_nil _ _ _ _ _ _) F Cap J) as (C & _ & _ & _ & _ & M & R & _).
 change (lo3K ka<=r<=M3K ka) in R.
 change (r mod 4^Z.of_nat (S (ka+7))=c3h ka) in M.
 assert (Band:0<=D03K ka+4*r<=4^Z.of_nat P) by (clear - LO D0 DM R;lia).
 rewrite <- E in C.
 pose proof (mergeU_core cl Hok Hr He P HP false (ka+7) (ka+7) (c3h ka)
   (KR P) (D03K ka) eq_refl D W B [] s n G T C) as Q.
 cbv zeta in Q. rewrite E in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & X & Y & Z0 & A & Labels).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Labels.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
   destruct Bs as [|d [|f tl]];try discriminate.
   injection Labels as V. apply N2Z.inj in V. subst d. reflexivity. }
 subst Bs. exists a,b,rho,m. exact (conj X (conj Y (conj Z0 A))).
Qed.
End lin3e238_cross.

Module lin3e238_down.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e20_zone lin3e223_place
 lin3e230_fire lin3e236_deposit lin3e236_back lin3e238_guard lin3e238_cross lin3e230_enter.
Local Open Scope nat_scope.
Definition down4 ka l rho m h Rt :=
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (even4 ka) tE) rho)))
   (tc tE *> [S0]^^(h-4) *> den Rt 0inf).
Theorem descend3 ka r s n G h Rt l :
 3<=ka -> (s<=2*LpN (third ka))%N ->
 (Z.of_N G-Z.of_N (bOf (third ka) s)=r)%Z ->
 allows3 ka r -> 4100<=h ->
 exists rho m,
 (rho<LpN (even4 ka))%N /\ merged4 ka r rho m /\
 upAt (front3 ka) l s n G (den (stored3 ka h Rt) 0inf) -[tm]->+
 down4 ka (ls l (btoks [bigToken s n])) rho m h Rt.
Proof.
 intros K T E F H.
 destruct (cross3 ka r s n G K T E F) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
 destruct (mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat h) (ls l (btoks [bigToken s n]))
   (den Rt 0inf) M ltac:(lia)) as (_ & R & Run).
 exists rho,m. split;[exact R|]. split;[exact A|].
 assert (P:1<=front3 ka) by (unfold front3,Pnx;lia).
 unfold upAt,stored3,down4. rewrite six3. cbn [runsZ].
 rewrite trailRuns_den,denA_some by exact P. cbn [runsB].
 replace (N.to_nat (N.of_nat h-4)) with (h-4) in Run by lia. rewrite Nat2N.id in Run |- *.
 eapply evstep_progress_trans;[apply Walk0|exact Run].
Qed.
End lin3e238_down.

Module lin3e239_band.
Import lin3e20_zone lin3e27_geo lin3e34_tr lin3e223_place lin3e224_cross lin3e230_fire lin3e236_deposit lin3e213_train lin3e216_room lin3e238_guard
 lin3e238_cross lin3e40_l3 lin3e38_lvl lin3e104_cst lin3e212_cost lin3e214_ceiling lin3e212_merge lin3e221_loop lin3e225_path lin3e225_short
 lin3e226_train lin3e226_space lin3e233_pass lin3e233_train lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope.
Lemma allows_range ka r : allows3 ka r -> 0<=r /\ 4*r<=4^Z.of_nat (front3 ka).
Proof.
 intros ((_ & B & _) & C).
 unfold capS in C. cbn [length] in C. change (Z.of_nat 0) with 0 in C.
 rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 assert (D:r<=M3K ka).
 { unfold vL in C. pose proof lam3_ge. nia. }
 unfold lo3K in B. unfold M3K in D. change (PL ka 2) with (front3 ka) in D. lia.
Qed.
Lemma fourth_space n h :
 let ka:=level n in let P:=upperP ka in
 Z.of_nat h<=4*p4 (even3 n)+32*p4 P ->
 2*Z.of_nat h<=p4 (even4 ka).
Proof.
 intros ka P H.
 assert (B:(S (S (even3 n))<=even4 ka)%nat).
 { pose proof (far_scales n) as F.
   unfold even3,z3,span3,exitSize,trainExit,childP,third,even4,front3,ka,qHigh,Pnx in *.
   lia. }
 assert (A:(S (S P)<=even3 n)%nat) by (unfold P,ka,even3,z3,third,Pnx;lia).
 pose proof (compare_p4 _ _ A) as C. pose proof (compare_p4 _ _ B) as D.
 rewrite !fourS in C,D. pose proof (four_pos P). lia.
Qed.
Definition debt4 ka r h := lin3e212_merge.debit (front3 ka) r-Z.of_nat (h-4).
Lemma band4 ka r h : (3<=ka)%nat -> allows3 ka r ->
 2*Z.of_nat h<=p4 (even4 ka) ->
 p4 (even4 ka)<=2*debt4 ka r h /\ 2*debt4 ka r h<3*p4 (even4 ka).
Proof.
 intros K F H.
 destruct (allows_range _ _ F) as (L & B).
 assert (R:SzOK (front3 ka)) by exact (szPL ka 2 K).
 pose proof (merge_floor _ R _ L).
 pose proof (ceiling _ R _ ltac:(unfold front3,Pnx;lia) B).
 assert (E:even4 ka=PEof (front3 ka)) by (unfold even4,PEof;lia).
 unfold debt4,lin3e212_merge.debit. rewrite E,p4_eq in H |- *. lia.
Qed.
End lin3e239_band.

Module lin3e239_edge.
Import lin3r_rules lin3b1_jump lin3b2_rle lin3r13_psi lin3r19_jump lin3e9_unit lin3e20_zone lin3e27_merge lin3e236_deposit lin3e213_train
 lin3e190_merge lin3e212_merge lin3e213_contact lin3e220_boundary lin3e238_guard lin3e238_cross lin3e238_down lin3e239_band lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition mass4 ka r h :=
 let P:=front3 ka in
 Z.to_nat (r+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat h).
Lemma merged_values ka r rho m h :
 (rho<LpN (even4 ka))%N -> merged4 ka r rho m -> 4<=h ->
 let q:=even4 ka in let F:=evenF q in
 (rho<=maxSN F)%N /\ debt q rho (h-4)=debt4 ka r h /\
 mass F rho (N.to_nat m) (h-4)=mass4 ka r h.
Proof.
 intros J (O & D) H q F.
 assert (A:(rho<=maxSN F)%N) by (change (rho<=LpN (even4 ka)-1)%N;lia).
 pose proof (used_psi F rho rho (or_introl eq_refl) A (N.le_refl _)) as E.
 rewrite N.sub_diag in E.
 assert (V:PEof (front3 ka)=q) by (unfold q,even4,PEof;lia).
 change (psi F rho=charge4 ka r) in D. unfold charge4 in D.
 split;[exact A|]. split.
 - unfold debt,debt4,lin3e212_merge.debit. rewrite V. unfold F,evenF in E,D. unfold evenF. lia.
 - replace ((128*4^Z.of_nat (front3 ka)+1)*r)%Z
      with (128*4^Z.of_nat (front3 ka)*r+r)%Z in O by ring.
   unfold mass,mass4. cbv zeta. unfold psi in D. lia.
Qed.
Theorem fourth_contact ka r rho m h Rt l :
 3<=ka -> allows3 ka r -> 4<=h -> (2*Z.of_nat h<=p4 (even4 ka))%Z ->
 (rho<LpN (even4 ka))%N -> merged4 ka r rho m ->
 let q:=even4 ka in let D:=debt4 ka r h in let B:=mass4 ka r h in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D B /\
 down4 ka l rho m h Rt -[tm]->* point q D B l (den Rt 0inf).
Proof.
 intros K R H V J M q D B.
 pose proof (band4 ka r h K R V) as T. fold q D in T.
 destruct (merged_values _ _ _ _ _ J M H) as (A & E & W).
 pose proof (signed_contact q rho (N.to_nat m) (h-4) 0 l (den Rt 0inf) A) as P.
 fold q D B in E,W. cbv zeta in P. rewrite E,W in P.
 destruct P as (Run & Cut).
 destruct (select_contact _ _ _ _ _ _ _ Cut) as (_ & _ & _ & Ready).
 pose proof (four_pos q).
 split;[exact T|]. split;[apply Ready;clear - T H0;lia|exact Run].
Qed.
End lin3e239_edge.

Module lin3e240_size.
Import lin3e20_zone lin3e38_lvk lin3e224_cross lin3e230_fire lin3e236_deposit lin3e98_frz0 lin3e136_gap lin3e213_train lin3e240_guard lin3e238_cross
 lin3e221_loop lin3e225_path lin3e225_short lin3e226_space lin3e226_train lin3e233_pass lin3e233_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fourth_scale n : scales4 (even4 (level n)) (depositSize n).
Proof.
 pose proof (proj1 (deposit_scale n)) as A.
 pose proof (far_scales n) as F. pose proof (proj1 (exit_scale n)).
 unfold scales4,even4,depositSize,z3,third,span3,exitSize,trainExit,childP,front3,qHigh,Pnx in *.
 lia.
Qed.
Lemma rear_cost p : 10<=p ->
 (Z.of_nat (Nfz p)<=16*p4 p)%Z.
Proof.
 intro P. pose proof (frz_room0 p).
 pose proof (p4_Lp p) as L. rewrite fourS in L.
 pose proof (p4_lin p ltac:(lia)) as R. rewrite <-p4_eq in R. lia.
Qed.
End lin3e240_size.

Module lin3e241_size.
Import lin3e20_zone lin3e35_kap lin3e223_place lin3e224_cross lin3e230_fire lin3e236_deposit lin3e238_cross lin3e217_five lin3e218_return
 lin3e221_loop lin3e225_path lin3e226_space lin3e226_train lin3e233_pass lin3e233_train lin3e234_scale.
Local Open Scope nat_scope.
Definition odd4 n := 2+(depositSize n+even4 (level n)).
Lemma odd_later n : even3 n<=odd4 n.
Proof. unfold odd4. rewrite (proj2 (proj2 (deposit_scale n))). lia. Qed.
Lemma size961 :
 (N.of_nat (even3 1)=459188 /\ N.of_nat (even4 5)=502356 /\ N.of_nat (odd4 1)=961545)%N.
Proof.
 assert (D:depth 1=82417) by exact both_size.
 assert (B:(N.of_nat (depth 1)=82417)%N) by (rewrite D;vm_compute;reflexivity).
 clear D.
 assert (K:(N.of_nat (P0K 5)=7847)%N) by (rewrite P0K_5;vm_compute;reflexivity).
 unfold odd4,even3,even4,depositSize,z3,third,span3,exitSize,trainExit,childP,qHigh,front3,upperP,Pnx,PK.
 change (level 1) with 5. lia.
Qed.
End lin3e241_size.

Module lin3e242_limit.
Import lin3e38_lvk lin3e98_frz0 lin3e136_gap lin3e213_train lin3e216_room lin3e240_guard lin3e214_end lin3e240_finish lin3e240_size lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ending4 q p I := (16*trainValue4 q p I+16)%Z.
Definition finalSize q p := 2+(p+q).
Local Open Scope Z_scope.
Lemma ending_bounds q p I : scales4 q p -> within4 q I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof.
 intros S0a M e.
 destruct (train_bounds q p I S0a M) as (_ & L & U).
 pose proof (scale_square (p+q) ltac:(destruct S0a;lia)).
 assert (E:p4 e=16*p4 (p+q)).
 { change (p4 (S (S (p+q)))=16*p4 (p+q)). rewrite !fourS. lia. }
 assert (T:Z.of_nat e=Z.of_nat (p+q)+2) by (unfold e,finalSize;lia).
 unfold ending4. nia.
Qed.
Lemma far4 q p I g :
 let e:=finalSize q p in let V:=ending4 q p I-Z.of_nat (g-Nfz p) in
 scales4 q p -> within4 q I -> 32*p4 e<=Z.of_nat g ->
 (Nfz p<=g /\ 12*e<=g-Nfz p)%nat /\ 16*p4 e<=gdead e V.
Proof.
 intros e V H M G.
 pose proof (proj2 (ending_bounds _ _ _ H M)) as U. fold e in U.
 pose proof (rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 unfold gdead,V. rewrite fourS. lia.
Qed.
End lin3e242_limit.

Module lin3e242_fall.
Import lin3r_rules lin3r_round lin3k_phi lin3e38_lvk lin3e82_word lin3e98_frz0 lin3e107_cfold lin3e136_gap lin3e213_train lin3e213_contact
 lin3e240_guard lin3e240_finish lin3e240_pass lin3e136_d1 lin3e197_span lin3e242_limit lin3e82_tok lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition credit4 q p D B :=
 let e:=finalSize q p in
 (Z.of_nat (B+length (fzBL p (Nfz p)))+ending4 q p (value q D)
   +p4 (S e)-4*Z.of_nat e-4)%Z.
Definition rest4 q p D g :=
 gdead (finalSize q p) (ending4 q p (value q D)-Z.of_nat (g-Nfz p)).
Definition exit4 e l y b r :=
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind e b r).
Lemma finish4 q p D B g l tail c :
 let e:=finalSize q p in let I:=value q D in
 scales4 q p -> within4 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 left4 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e I H M G (W & V & m & R & A & ->).
 destruct (far4 _ _ _ _ H M G) as ((_ & Gap) & Paid).
 pose proof (proj1 (ending_bounds _ _ _ H M)) as F.
 fold e in Gap,Paid,F.
 set (x:=N.to_nat V+(g-Nfz p)).
 set (J:=(ending4 q p I-Z.of_nat (g-Nfz p))%Z).
 assert (Q:5<=e) by (unfold e,finalSize;destruct H;lia).
 assert (T:Rep (K1,[0],e,J) W (N.of_nat x)).
 { destruct R as (X & L & B0 & U).
   split;[exact X|]. split;[exact L|]. split;[reflexivity|].
   change (Eh [0%nat] W=(16*trainValue4 q p I+16-Z.of_nat (Nfz p-Nfz p)+Z.of_N V)%Z) in U.
   unfold J,x,ending4. lia. }
 pose proof (p4_lin e Q) as P. rewrite <-p4_eq in P.
 fold J in Paid.
 destruct (death_1 0 e J W (N.of_nat x) ltac:(lia) T
   ltac:(unfold J,x;lia) ltac:(unfold x;lia) ltac:(lia) l m tail) as (y & Run & Y).
 exists y,(Z.to_nat (gdead e J)).
 split.
 - change (m+cl K1 [0] W+N.to_nat V=B+length (fzBL p (Nfz p))) in A.
   unfold credit4. fold e I. unfold J,x in Y. rewrite fourS in Y |- *. lia.
 - split.
   + unfold rest4. fold e I J. lia.
   + rewrite Nat2N.id in Run. unfold x in Run. rewrite zsplit in Run.
     replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
End lin3e242_fall.

Module lin3e242_back.
Import lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret lin3e20_asc lin3e38_up lin3e223_place lin3e227_relay lin3e228_free lin3e228_loop lin3e229_facts
 lin3e230_cross lin3e230_loop lin3e221_loop lin3e223_cycle lin3e224_rear lin3e241_size lin3e197_span lin3e242_fall lin3e227_above lin3e34_tr
 lin3e38_fin lin3e25_body lin3e235_link lin3e236_stack.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma exit_walk e y b l Bs a r : Fin r ->
 exists Rt R0, savedRear y (lin3e197_span.behind e b r)=den Rt 0inf /\
 gapsR [N.of_nat y;a] ([S0]^^(N.to_nat (2-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (a-2)) *> den Rt 0inf /\
 exit4 e (ls (ls l (btoks Bs)) (btoks [a])) y b r =
   Walk l ([N.of_nat y;a]++Bs) 2 R0.
Proof.
 intro H.
 assert (B:Fin (lin3e197_span.behind e b r)).
 { unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exact H. }
 assert (S0a:Fin (savedRear y (lin3e197_span.behind e b r))).
 { unfold savedRear. apply Fin_app. apply Fin_pow. apply Fin_app. exact B. }
 destruct S0a as (Rt & U). destruct B as (R0 & V).
 exists Rt,R0. split;[exact U|]. split.
 - rewrite <-U,<-V. unfold savedRear. cbn [gapsR].
   replace (N.to_nat (N.of_nat y-2)) with (y-2) by lia. reflexivity.
 - unfold exit4,Walk,lin3w_wipe.CHr. rewrite <-V,btoks_app.
   change (btoks [N.of_nat y;a]) with [2;N.to_nat (N.of_nat y);2;N.to_nat a].
   rewrite Nat2N.id. reflexivity.
Qed.
Lemma return4 n N k i t l st u x Bs a y b r j :
 let ka:=level n in let d:=balanceAt ka i t in
 let c:=exit4 (odd4 n) (ls (ls (relayLeft ka N k i t l) (btoks Bs)) (btoks [a])) y b r in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 lin3e228_loop.window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> (2<=a)%N -> 2<=y ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z -> Fin r ->
 exists Rt, savedRear y (lin3e197_span.behind (odd4 n) b r)=den Rt 0inf /\
 resumed n N k i t l Rt st a c.
Proof.
 intros ka d c I J K W A F C L T B Y V H.
 destruct (exit_walk (odd4 n) y b (relayLeft ka N k i t l) Bs a r H)
   as (Rt & R0 & U & E & G).
 exists Rt. split;[exact U|]. unfold c. rewrite G.
 assert (D:ge2 [N.of_nat y;a]) by (repeat constructor;lia).
 exact (stacked_loop n N k i t l st u x Bs a Rt j [N.of_nat y;a] 2 R0
    I J K W A F C L T D (N.le_refl _) E V).
Qed.
End lin3e242_back.

Module lin3e242_exit.
Import lin3r_rules lin3e98_frz0 lin3e213_contact lin3e240_guard lin3m2_ahalf lin3e240_pass lin3e242_limit lin3e242_fall lin3e82_tok lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition output4 q p D B g l tail dst :=
 let e:=finalSize q p in
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 dst=exit4 e l y b tail.
Theorem through4 q p D B g l tail :
 scales4 q p -> (32*p4 (finalSize q p)<=Z.of_nat g)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> tail) -[tm]->+ dst /\
 output4 q p D B g l tail dst.
Proof.
 intros H G Band R.
 pose proof (wake_band q D ltac:(destruct H;lia) (proj1 Band) (proj2 Band)) as M.
 pose proof (proj1 (proj1 (far4 _ _ _ g H M G))) as E.
 destruct (pass4 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail)
    H (le_n _) Band R) as (c & A & Y).
 rewrite <-zsplit in A. replace (Nfz p+(g-Nfz p)) with g in A by lia.
 destruct (finish4 q p D B g l tail c H M G Y) as (y & b & L & U & Walk).
 eexists. split;[exact (evstep_progress_trans _ _ _ _ A Walk)|].
 exists y,b. exact (conj L (conj U eq_refl)).
Qed.
End lin3e242_exit.

Module lin3e243_affine.
Import lin3e27_geo lin3e38_k2 lin3e39_link lin3e39_inst lin3e237_affine lin3e237_amount lin3e238_range lin3e40_l3.
Local Open Scope Z_scope.
Definition shift3 ka n := Nat.iter n (scG lam3 (kap3K ka)).
Definition origin3 ka n := Nat.iter n (next3 ka).
Lemma budget_next ka u : (3<=ka)%nat ->
 budget3 ka (next3 ka u)=scG lam3 (kap3K ka) (budget3 ka u).
Proof.
 intro K. apply (proj2 (vL_aff lam3 lam3_ge _ _ _)).
 rewrite !triple_factor by exact K.
 unfold next3. rewrite vL_T4G,<-lam3_eq.
 rewrite !Z.mul_assoc,(Z.mul_comm _ lam3),Z.mul_assoc. reflexivity.
Qed.
Local Opaque budget3 next3 scG kap3K.
Lemma budget_shift ka n u : (3<=ka)%nat ->
 budget3 ka (origin3 ka n u)=shift3 ka n (budget3 ka u).
Proof.
 intro K. unfold origin3,shift3. induction n as [|n IH];[reflexivity|].
 change (budget3 ka (next3 ka (Nat.iter n (next3 ka) u)) =
   scG lam3 (kap3K ka) (Nat.iter n (scG lam3 (kap3K ka)) (budget3 ka u))).
 rewrite (budget_next _ _ K). exact (f_equal _ IH).
Qed.
Lemma scaled_origin ka n u :
 vL lam2 (kap2K ka) (origin3 ka n u)=lam3^Z.of_nat n*vL lam2 (kap2K ka) u.
Proof.
 unfold origin3. induction n as [|n IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL lam2 (kap2K ka) (T4G lam2 (kap2K ka) (Nat.iter n (next3 ka) u)) =
     lam3^Z.of_nat (S n)*vL lam2 (kap2K ka) u).
   rewrite vL_T4G,<-lam3_eq,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma scaled_pos ka n u : 0<=u -> 1<=kap2K ka -> 0<=origin3 ka n u.
Proof.
 intros U A. pose proof (scaled_origin ka n u) as E.
 assert (B:1<=lam3^Z.of_nat n) by (pose proof lam3_ge;pose proof (Z.pow_pos_nonneg lam3 (Z.of_nat n) ltac:(lia) ltac:(lia));lia).
 unfold vL,lam2 in E. nia.
Qed.
Lemma scale_price n : lam3^Z.of_nat n<=3^Z.of_nat (100*n).
Proof.
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l. split;[pose proof lam3_ge;lia|vm_compute;discriminate].
Qed.
End lin3e243_affine.

Module lin3e243_tiny.
Import lin3e243_affine lin3e238_small lin3e20_zone lin3e27_geo lin3e27_cert lin3e38_k2 lin3e35_kap lin3e223_place lin3e227_relay lin3e228_free
 lin3e228_loop lin3e236_fresh lin3e238_formula lin3e238_capacity lin3e38_fin lin3e228_capacity.
Local Open Scope Z_scope.
Local Opaque kap2K lin3e224_class.balanced lin3e92_inv.remT capL.
Lemma scaled_tiny ka i t rs y j n :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+100*n+length rs<=17*j)%nat ->
 tiny3 ka (origin3 ka n (last rs 0)).
Proof.
 intros K R (((_ & Bounds & Geo & Nonneg) & _) & _ & _ & First0) W L.
 destruct rs as [|h tl];[contradiction|].
 set (k:=kap2K ka) in *. set (u:=last (h::tl) 0) in *.
 set (M:=M2K ka). set (d:=balanceAt ka i t) in *.
 change (d=lam2*h+k) in First0.
 change (GeoL lam2 k (h::tl)) in Geo.
 assert (K0:1<=k) by exact (kap_positive ka K).
 assert (Hu:In u (h::tl)).
 { unfold u. clear. revert h. induction tl as [|a tl IH];intro h;[left;reflexivity|right;exact (IH a)]. }
 assert (P:0<=u).
 { rewrite Forall_forall in Bounds. specialize (Bounds u Hu). unfold lo2K in Bounds. lia. }
 pose proof (scaled_pos ka n u P K0) as O. split;[exact O|]. split;[exact K0|].
 assert (Hh:0<=vL lam2 k h) by (inversion Nonneg;assumption).
 pose proof (forward_capacity ka i t j K (window_checks _ _ _ _ K W)) as T.
 cbv zeta in T. fold (balanceAt ka i t) in T. fold d k M in T.
 rewrite (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _) First0) in T.
 assert (H:2<=lam2) by (unfold lam2;lia).
 pose proof (capL_anti lam2 (vL lam2 k M) (lam2*vL lam2 k h) (vL lam2 k h) (17*j)%nat (240+100*n+length tl)%nat H
    ltac:(nia) ltac:(cbn [length] in L;lia) T) as F.
 pose proof (shift_capacity _ _ _ _ _ _ H Geo F) as B.
 assert (U:0<=vL lam2 k u) by (unfold vL;nia).
 pose proof (cap_three lam2 _ _ _ ltac:(change (3<=lam2);unfold lam2;lia) U B) as Q.
 apply (room_tiny lam2 _ _ _ M eq_refl O K0).
 2:{ unfold k. rewrite scaled_origin. fold u k.
     rewrite Nat2Z.inj_add,Z.pow_add_r in Q by lia.
     rewrite Z.mul_assoc. eapply Z.le_trans;[|exact Q].
     apply Z.mul_le_mono_nonneg_r;[exact U|]. apply Z.mul_le_mono_nonneg_l;
       [apply Z.pow_nonneg;lia|apply scale_price]. }
 unfold M,M2K,upperP. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
End lin3e243_tiny.

Module lin3e243_guard.
Import lin3e9_inv lin3e27_geo lin3e34_tr lin3e38_k2 lin3e39_inst lin3e228_free lin3e228_loop lin3e236_fresh lin3e243_affine lin3e243_tiny
 lin3e237_amount lin3e238_range lin3e238_residue lin3e40_l3 lin3e238_guard.
Local Open Scope Z_scope.
Theorem shift_guard ka i t rs y j n :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+100*n+length rs<=17*j)%nat ->
 16*Z.of_nat (length rs)+2*Z.of_nat (ka+7)+2<=4*Z.of_nat i-6-8*Z.of_nat t ->
 allows3 ka (shift3 ka n (budget3 ka (last rs 0))).
Proof.
 intros K R A W L E. rewrite <-budget_shift by exact K.
 destruct (third_range ka _ K (scaled_tiny ka i t rs y j n K R A W L)) as ((B & D) & V).
 assert (H:(mZ (ka+7) | vL lam2 (kap2K ka) (origin3 ka n (last rs 0)))).
 { rewrite scaled_origin. apply Z.divide_mul_r. exact (deep_class ka i t rs y _ K R A E). }
 pose proof (third_class ka _ K H) as C.
 split;[exact (conj C (conj B V))|].
 unfold capS. cbn [length]. change (Z.of_nat 0) with 0.
 rewrite !Z.pow_0_r,!Z.mul_1_l. apply (vL_mono' lam3 lam3_ge). exact D.
Qed.
End lin3e243_guard.

Module lin3e243_place.
Import lin3e9_unit lin3e9_inv lin3e30_carry lin3e27_inv lin3e34_tr lin3e39_inst lin3e227_upper lin3e236_fresh lin3e236_deposit lin3e238_guard
 lin3e40_l3 lin3e238_cross lin3e241_size lin3e214_end lin3e227_room lin3e42_fast lin3e221_loop lin3e213_train lin3e216_room lin3e40_lvg lin3e38_lvl
 lin3e93_sweep.
Local Open Scope Z_scope.
Definition pre3 ka := InvL (front3 ka) (ka+7) (c3h ka) lam3 (kap3K ka) (lo3K ka) (M3K ka).
Definition zone3 ka st := [lvOf (front3 ka) st].
Definition post3 ka r y : lst :=
 let P:=front3 ka in let G:=N.of_nat (y-2) in
 ([r],topSix ka,Some (Z.to_N (gz G+4*r-KR P-tollL P)),None).
Lemma front_room n y :
 let ka:=level n in
 p4 (odd4 n)<=Z.of_nat y ->
 B0of (front3 ka) (M3K ka)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros ka Y. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 apply large_B0.
 - exact (regA_PL ka 2 K).
 - unfold M3K. change (PL ka 2) with (front3 ka).
   generalize (4^Z.of_nat (front3 ka)). intro. lia.
 - set (P:=front3 ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=odd4 n)%nat).
   { pose proof (proj1 (deposit_scale n)). unfold odd4,even4,P,ka. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H.
   pose proof (four_pos P). nia.
Qed.
Theorem initial_front n r y X :
 let ka:=level n in
 p4 (odd4 n)<=Z.of_nat y -> allows3 ka r ->
 AscV (front3 ka) (Z.of_N X) r (zone3 ka (freshL [] y)) X (zone3 ka (post3 ka r y)) /\
 pre3 ka (post3 ka r y).
Proof.
 intros ka H (F & C).
 pose proof (lvg3_K ka ltac:(unfold ka,level;lia)) as V.
 change (PL ka 2) with (front3 ka) in V.
 assert (U:pre3 ka (freshL [] y)) by (split;[apply TrGL_nil|exact (front_room n y H)]).
 destruct (lvG_place _ _ _ _ _ _ _ _ _ _ _ V (Z.of_N X) r [] (N.of_nat (y-2)) None []
   U F C) as (A & B & _).
 rewrite N2Z.id in A. exact (conj A B).
Qed.
End lin3e243_place.

Module lin3e243_range.
Import lin3e35_kap lin3e236_turns lin3e237_amount lin3e238_guard lin3e224_class lin3e228_loop lin3e243_affine lin3e243_guard lin3e221_start
 lin3e221_next lin3e83_law lin3e137_cnt lin3e210_six lin3e224_margin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma early_window i t j :
 largeExp 5 i t -> 2<=j -> (4*(Z.of_nat i+8*Z.of_nat j+20)+2*(2+(Z.of_nat t+2*Z.of_nat j))+25<=Z.of_nat 7847)%Z ->
 window 5 i t j.
Proof.
 intros E J M. split;[exact E|]. split;[exact J|].
 unfold margin,smallIndex,pK. rewrite P0K_5. lia.
Qed.
Lemma room256 : 256<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Definition series3 ka r h := forall n, n<=h -> allows3 ka (shift3 ka n r).
Lemma guards64 rs y : length rs=2 -> ready4 5 49 10 rs y ->
 series3 5 (budget3 5 (last rs 0%Z)) 32.
Proof.
 intros Len H n B.
 assert (W:window 5 49 10 204).
 { apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. }
 exact (shift_guard 5 49 10 rs y 204 n ltac:(clear;lia)
   ltac:(intro Q;rewrite Q in Len;discriminate) (proj1 (proj1 H)) W
   ltac:(rewrite Len;clear - B;lia) ltac:(rewrite Len;clear;lia)).
Qed.
End lin3e243_range.

Module lin3e243_rear.
Import lin3b2_rle lin3c3_marker lin3e20_zone lin3e34_tr lin3e38_up lin3e223_place lin3e227_upper lin3e236_fresh lin3e236_deposit lin3e241_size
 lin3e221_loop lin3e243_place lin3e228_loop lin3e227_above lin3e25_body lin3e197_span.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition far3 n g tail:=mk6 *> lin3e197_span.behind (odd4 n) g tail.
Lemma expose3 n y g tail : Fin tail ->
 exists Rt, far3 n g tail=den Rt 0inf /\
 savedRear y (lin3e197_span.behind (odd4 n) g tail) =
 denZ (front3 (level n)) (zone3 (level n) (freshL [] y)) Rt.
Proof.
 intro R. assert (H:Fin (far3 n g tail)).
 { unfold far3,lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (Rt & E). exists Rt. split;[exact E|].
 change (savedRear y (lin3e197_span.behind (odd4 n) g tail) =
   denZ (front3 (level n)) [([N.of_nat (y-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id.
 unfold savedRear,far3 in *. rewrite E. reflexivity.
Qed.
Lemma fresh_suffix n N k i t l rs y c R R' :
 den R 0inf = den R' 0inf ->
 Loop n N k i t l R (freshL rs y) c -> Loop n N k i t l R' (freshL rs y) c.
Proof.
 intros E (A & H). split;[exact A|].
 set (ka:=level n) in *.
 assert (Z0:denZ (upperP ka) (zone ka (freshL rs y)) R =
    denZ (upperP ka) (zone ka (freshL rs y)) R').
 { unfold zone,freshL. cbn [zoneOf lvOf]. rewrite !denZ_cons.
   cbn [runsA runsB runsZ]. rewrite E. reflexivity. }
 rewrite <- Z0. exact H.
Qed.
End lin3e243_rear.

Module lin3e244_cap.
Import lin3e27_geo lin3e34_tr lin3e39_link lin3e38_up lin3e39_inst lin3e238_guard lin3e40_l3 lin3e243_place lin3e243_affine lin3e243_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma shift_add ka n m r :
 vL lam3 (kap3K ka) (shift3 ka (m+n) r)=
 lam3^Z.of_nat m*vL lam3 (kap3K ka) (shift3 ka n r).
Proof.
 induction m as [|m IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL lam3 (kap3K ka) (scG lam3 (kap3K ka) (shift3 ka (m+n) r)) =
     lam3^Z.of_nat (S m)*vL lam3 (kap3K ka) (shift3 ka n r)).
   rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma series_cap ka r h n rs :
 series3 ka r h -> (length rs+n<=h)%nat ->
 capS lam3 (kap3K ka) (M3K ka) (shift3 ka n r) rs.
Proof.
 intros S0a L. set (m:=length rs) in *.
 pose proof (proj2 (S0a _ L)) as C.
 pose proof (proj2 (proj2 (proj1 (S0a n ltac:(lia))))) as A.
 unfold capS in C |- *. cbn [length] in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 rewrite shift_add in C.
 fold m. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;
   [apply Z.pow_nonneg;pose proof lam3_ge;lia|exact C]].
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia. apply Z.mul_le_mono_nonneg_r;[exact A|].
 apply Z.pow_le_mono_l. split;vm_compute;discriminate.
Qed.
Definition aligned3 ka d st :=
 pre3 ka st /\ First (ka+7) (c3h ka) lam3 (kap3K ka) (lo3K ka) d (rsOf st).
Lemma align3 ka d st :
 allows3 ka (scG lam3 (kap3K ka) d) ->
 pre3 ka st -> (match rsOf st with []=>True | x::_=>x=d end) ->
 aligned3 ka (scG lam3 (kap3K ka) d) st.
Proof.
 intros ((M & B & V) & _) P H. split;[exact P|].
 split;[exact M|]. split;[exact B|].
 destruct (rsOf st) as [|x tl];[exact V|]. rewrite H. reflexivity.
Qed.
End lin3e244_cap.

Module lin3e245_last.
Import lin3e9_unit lin3e9_inv lin3e27_geo lin3e34_tr lin3e38_up lin3e39_inst lin3e236_deposit lin3e40_l3 lin3e40_lvg lin3e38_lvl lin3e244_cap
 lin3e229_last.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition frontLast ka d st := last (newLv (KR (front3 ka)) d (rsOf st)) 0.
Definition fits3 ka d st := capS lam3 (kap3K ka) (M3K ka) d (rsOf st).
Definition bounded3 ka x :=
 x mod mZ (ka+7)=c3h ka /\ 0<=x /\ 4*x<=4^Z.of_nat (front3 ka).
Lemma front_last ka d st : (3<=ka)%nat -> aligned3 ka d st -> fits3 ka d st ->
 bounded3 ka (frontLast ka d st) /\ 0<=vL lam3 (kap3K ka) d /\
 exists tl, length tl=length (rsOf st) /\ GeoL lam3 (kap3K ka) (d::tl) /\
 frontLast ka d st=last (d::tl) 0.
Proof.
 intros K [[T G] F] H.
 pose proof (lvg3_K ka K) as A. change (PL ka 2) with (front3 ka) in A.
 pose proof (crossG_core _ _ _ _ _ _ _ _ _ _ _ A (rsOf st) d 4096%N T F
   H (N.le_refl _)) as B.
 cbv zeta in B. rewrite <- (newLv_eq _ _ eq_refl) in B.
 destruct B as (_ & (_ & _ & R & V) & L & _ & _ & C & X & _ & _ & tl & E).
 unfold frontLast. split.
 - unfold bounded3. split;[exact C|].
   destruct A as (_ & _ & _ & L0 & _).
   unfold M3K in X. change (PL ka 2) with (front3 ka) in X.
   clear - X L0. lia.
 - rewrite E in V,R,L |- *. split;[exact (Forall_inv V)|].
   exists tl. cbn [length] in L. exact (conj (Nat.succ_inj _ _ L) (conj R eq_refl)).
Qed.
Lemma rising3 ka d e st st' : (3<=ka)%nat ->
 aligned3 ka d st -> fits3 ka d st -> aligned3 ka e st' -> fits3 ka e st' ->
 e=lam3*d+kap3K ka ->
 (length (rsOf st')=length (rsOf st) \/ length (rsOf st')=S (length (rsOf st))) ->
 frontLast ka d st<=frontLast ka e st'.
Proof.
 intros K P F Q B E L.
 destruct (front_last _ _ _ K P F) as (_ & V & rs & J & R & X).
 destruct (front_last _ _ _ K Q B) as (_ & _ & ss & M & T & Y).
 rewrite X,Y. eapply last_rises;[|exact E|exact V|exact R|exact T|rewrite J,M;exact L].
 exact (proj1 (proj2 (lvg3_K ka K))).
Qed.
End lin3e245_last.

Module lin3e245_cross.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc
 lin3e27_merge lin3e34_tr lin3e38_up lin3e223_place lin3e236_deposit lin3e40_l3 lin3e238_cross lin3e40_lvg lin3e38_lvl lin3e244_cap lin3e245_last
 lin3e40_cross lin3e15_inst lin3e15_ucls.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition labels3 ka d rs s n Bs :=
 let K:=KR (front3 ka) in
 map Z.of_N (rev Bs)=Z.of_N (bigToken s n)::
 map (fun x=>K+6-3*x) (removelast (newLv K d rs)).
Definition height3 ka x := 128*4^Z.of_nat (front3 ka)*x+PEc (S (front3 ka)) (KR (front3 ka)) true.
Theorem front_trail ka d rs g gf s n G :
 let st:lst:=(rs,topSix ka,Some g,Some gf) in let P:=front3 ka in
 let x:=frontLast ka d st in let L:=topSix ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 aligned3 ka d st -> fits3 ka d st ->
 exists Bs s1 n1 rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs s1 n1 (L-ue (ucz3 lin3k_phi.pA)) /\
 mergeB (S P) s1 n1 (L-ue (ucz3 lin3k_phi.pA)) (dtsN P)=Some (even4 ka,rho,m) /\
 labels3 ka d rs s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE (even4 ka) tE) rho=height3 ka x.
Proof.
 intros st P x L K T E [[V _] F] A.
 pose proof (lvg3_K ka K) as H. change (PL ka 2) with (front3 ka) in H. fold P in H.
 pose proof H as U.
 destruct H as (HP & _ & (Hok & Hr & He) & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ U rs d L V F A J)
   as (C & _ & _ & R & X & M & Z0 & _).
 rewrite <- (newLv_eq _ _ eq_refl) in X,M,Z0,R.
 change (rAt (KR P) d (map gz (gapsOf P rs))=x) in X.
 assert (Band:0<=D03K ka+4*last (newLv (KR P) d rs) 0<=4^Z.of_nat P)
   by (clear - LO D0 DM Z0;lia).
 change (last (newLv (KR P) d rs) 0 mod 4^Z.of_nat (S (ka+7))=c3h ka) in M.
 rewrite <-E in C.
 pose proof (mergeU_core (ucz3 lin3k_phi.pA) Hok Hr He P HP false (ka+7) (ka+7) (c3h ka) (KR P) (D03K ka)
   eq_refl D W B (gapsOf P rs) s n G T C) as Q.
 cbv zeta in Q. rewrite E,X,R in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & T1 & T2 & O & Y & Z1).
 exists Bs,a,b,rho,m. exact (conj T1 (conj T2 (conj Z1 (conj O Y)))).
Qed.
End lin3e245_cross.

Module lin3e245_fund.
Import lin3e9_unit lin3e9_inv lin3e27_law lin3e34_tr lin3e227_upper lin3e236_deposit lin3e238_cross lin3e241_size lin3e42_fast lin3e221_loop
 lin3e213_train lin3e216_room lin3e245_last lin3e230_cost lin3e230_tight lin3e214_end lin3e19_cert lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma reserve3 n y :
 p4 (odd4 n)<=Z.of_nat y ->
 let P:=front3 (level n) in 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y.
Proof.
 intros Y P.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=odd4 n)%nat).
 { pose proof (proj1 (deposit_scale n)). unfold odd4,even4,P. lia. }
 pose proof (compare_p4 _ _ Q) as H.
 rewrite !fourS,p4plus in H. pose proof (four_pos P). nia.
Qed.
Lemma frozen3_room n y a b :
 p4 (odd4 n)<=Z.of_nat y -> 0<=a -> bounded3 (level n) b ->
 let P:=front3 (level n) in
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros Y A (_ & _ & D) P. fold P in D.
 assert (H:RegA P) by exact (regA_PL (level n) 2 ltac:(unfold level;lia)).
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 pose proof (reserve3 _ _ Y) as E. cbv zeta in E. fold P in E.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
Definition funded3 ka y (st:lst) :=
 let P:=front3 ka in
 match st with (_,_,Some _,Some gf) =>
 debB (2*P+3)=true /\ 0<=U16' P /\ Z.of_nat y<=2*thirdGap P gf
 | _ => False end.
End lin3e245_fund.

Module lin3e245_window.
Import lin3e9_inv lin3e236_deposit lin3e40_l3 lin3e238_cross lin3e28_cert.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition residue3 ka :=
 Z.to_N ((-15*Z.of_nat (front3 ka)-26-5*c3h ka) mod mZ (ka+7)).
Definition lifts3 ka k :=
 forall a, (a<4)%N ->
 winC (even4 ka) (ka+7) (ka+8) k (residue3 ka+a*4^N.of_nat (S (ka+7)))=true.
Lemma front_lifts : lifts3 5 3.
Proof.
 intros a H. assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
End lin3e245_window.

Module lin3e245_lift.
Import lin3e9_inv lin3e236_deposit lin3e40_l3 lin3e238_cross lin3e229_window lin3e28_cert lin3e245_window.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem lifted_front ka k Y : 0<=Y -> lifts3 ka k ->
 Y mod mZ (ka+7)=(-15*Z.of_nat (front3 ka)-26-5*c3h ka) mod mZ (ka+7) ->
 winC (even4 ka) (ka+7) (ka+8) k (Z.to_N Y mod 4^N.of_nat (S (ka+8)))=true.
Proof.
 intros P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S (ka+7))=residue3 ka)%N).
 { unfold residue3. rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S (ka+7)))) with (N.of_nat (S (ka+7))) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S (ka+7))) (Z.to_N Y) (residue3 ka) ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 replace (ka+8)%nat with (S (ka+7)) at 2 by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
End lin3e245_lift.

Module lin3e245_mod.
Import lin3e9_inv lin3e20_zone lin3e223_place lin3e236_deposit lin3e40_l3 lin3e229_hit lin3e35_wok lin3e37_winc.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma front_mod ka b c d :
 (3<=ka)%nat ->
 b mod mZ (ka+7)=c3h ka -> c mod mZ (ka+7)=c3h ka ->
 hitY (front3 ka) b c d mod mZ (ka+7)=
 (-15*Z.of_nat (front3 ka)-26-5*c3h ka) mod mZ (ka+7).
Proof.
 intros K B C. set (m:=mZ (ka+7)) in *.
 pose proof (P_ka ka K) as P. assert (H:0<m) by apply mZ_pos.
 destruct (pow_divide ka K 4 (Z.of_nat (S (ka+7))) (Z.of_nat (front3 ka))
   ltac:(unfold front3,upperP,Pnx;lia)) as (u & E).
 change (4^Z.of_nat (front3 ka)=u*m) in E.
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY. rewrite E.
 replace (u*m*(32+128*(d-b))-15*Z.of_nat (front3 ka)-26-b-4*c) with
  (-15*Z.of_nat (front3 ka)-26-5*c3h ka+
    (u*(32+128*(d-b))-b/m-4*(c/m))*m) by nia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3e245_mod.

Module lin3e245_test.
Import lin3e9_unit lin3e9_inv lin3e27_merge lin3e227_upper lin3e236_deposit lin3e40_l3 lin3e238_cross lin3e42_fast lin3e38_lvl lin3e229_hit
 lin3e28_cert lin3e245_window lin3e245_last lin3e245_mod lin3e245_lift.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma priced3 ka b c :
 (3<=ka)%nat -> 0<=b -> 0<=c ->
 let P:=front3 ka in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.of_N (Z.to_N (gz G+4*c-KR P-tollL P))=hitCost P b c.
Proof.
 intros K B C P G. pose proof (lvg3_K ka K) as H. change (PL ka 2) with (front3 ka) in H. fold P in H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _).
 fold (tollL P) in A,D.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold gz,G,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Definition passes3 ka k d st :=
 match st with
 | (_,_,Some g,Some _) =>
 let Y:=hitValue (front3 ka) (frontLast ka d st) (Z.of_N g) in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (even4 ka) /\
 winC (even4 ka) (ka+7) (ka+8) k (Z.to_N Y mod 4^N.of_nat (S (ka+8)))=true
 | _ => False end.
Lemma test3 ka k b c d g : (3<=ka)%nat -> lifts3 ka k ->
 bounded3 ka b -> bounded3 ka c -> bounded3 ka d -> b<=d ->
 g=hitCost (front3 ka) b c ->
 let Y:=hitValue (front3 ka) d g in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (even4 ka) /\
 winC (even4 ka) (ka+7) (ka+8) k (Z.to_N Y mod 4^N.of_nat (S (ka+8)))=true.
Proof.
 intros K W (B & B0 & _) (C & C0 & C1) (_ & _ & D1) L ->.
 cbv zeta. rewrite hit_closed by exact (proj1 (regA_PL ka 2 K)).
 destruct (hit_band _ _ _ _ (proj1 (regA_PL ka 2 K)) (conj B0 L) C0 C1 D1) as (T & U).
 exact (conj T (conj U (lifted_front _ _ _ T W (front_mod _ _ _ _ K B C)))).
Qed.
End lin3e245_test.

Module lin3e245_fire.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3r13_psi lin3e9_unit lin3e9_inv lin3e16_child lin3e20_carry lin3e20_asc
 lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e236_deposit lin3e40_l3 lin3e238_cross lin3e243_place lin3e229_hit lin3e28_cert lin3e244_cap
 lin3e245_last lin3e245_test lin3e230_cost lin3e230_enter lin3e245_cross lin3e245_fund lin3e28_carry lin3e17_valb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fourthSize ka := S (Pnx (front3 ka)).
Definition fired4 ka x g rho m s2 inc :=
 let P:=front3 ka in let c:=(2*P+3)%nat in let q:=fourthSize ka in
 (s2<=2*LpN q)%N /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 15*psi (FO q tE) s2=CD P-30*FF c*(height3 ka x-(Z.of_N g-4)) /\
 3*(Z.of_N inc+cO q s2)=3*cE (S c) rho+3*(Z.of_N g-4)+2*FF c+12*Z.of_nat c+55.
Definition measured4 ka x g rho m s inc :=
 fired4 ka x g rho m s inc /\ psi (FE (even4 ka) tE) rho=height3 ka x.
Theorem fire_measured4 ka k d rs g gf s n G y :
 let st:lst:=(rs,topSix ka,Some g,Some gf) in let P:=front3 ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 aligned3 ka d st -> fits3 ka d st -> passes3 ka k d st -> funded3 ka y st ->
 exists Bs rho m s2 inc,
 labels3 ka d rs s n Bs /\ ge2 Bs /\
 measured4 ka (frontLast ka d st) g rho m s2 inc /\
 Z.of_nat y<=2*thirdGap P gf /\
 forall l Rt, upAt P l s n G (denZ P (zone3 ka st) Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+m)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros st P K T E H A (Y0 & Y5 & W) (D & U & B).
 destruct (front_trail ka d rs g gf s n G K T E H A)
   as (Bs & a & b & rho & m & X & M & Z0 & O & J).
 destruct H as ([_ [_ Hg]] & _).
 destruct (mergeB_ok (S P) a b _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 set (c:=(2*P+3)%nat). set (q:=fourthSize ka).
 assert (Q:even4 ka=S c) by (unfold even4,c,P;lia).
 assert (Q':(2*c+3)%nat=q) by (unfold q,fourthSize,c,P,Pnx;lia).
 assert (G4:Z.of_N (g-4)=Z.of_N g-4) by (clear - Hg;lia).
 set (x:=frontLast ka d st).
 assert (C:certC c rho (g-4) (ka+7) (ka+8) k=true).
 { apply (certC_intro c (even4 ka) rho (g-4) (hitValue P x (Z.of_N g)) _ _ _
     Q ltac:(unfold c;lia) I ltac:(clear - Hg;lia));[|exact Y0|exact Y5|exact W].
   rewrite J,G4. reflexivity. }
 destruct (certC_dec _ _ _ _ _ _ D C) as (ct & s2 & inc & HC & T2).
 fold P c in HC,T2. rewrite Q' in HC,T2.
 destruct (e20_carry_value _ _ _ _ _ _ _ _ _ HC T2) as (V & L).
 rewrite <- Q,J,G4 in V. rewrite G4 in L.
 exists Bs,rho,m,s2,inc. split;[exact Z0|]. split;[exact (proj1 X)|]. split.
 - split;[|exact J]. split;[exact T2|]. split;[exact O|]. split.
   + change (Z.of_nat 4) with 4 in V. rewrite Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V. exact V.
   + change (Z.of_nat 4) with 4 in L. refine (eq_trans L _). unfold c,P. ring.
 - split;[exact B|]. rewrite Q in M.
   exact (enter_child P s n G _ g gf Bs a b _ rho m ct s2 inc
      ltac:(pose proof (proj1 (lvg3_K ka K)) as H0;exact (Nat.le_trans 1 2 _ ltac:(lia) H0))
      X M Hg HC ltac:(unfold thirdGap in B |- *;fold P in B;clear - B;lia) U).
Qed.
End lin3e245_fire.

Module lin3e246_frozen.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e223_place lin3e224_cross lin3e227_upper lin3e230_fire lin3e236_deposit lin3e238_cross lin3e241_size
 lin3e221_loop lin3e213_train lin3e216_room lin3e38_sz lin3e39_sz lin3e42_fast lin3e225_path lin3e226_train lin3e226_space lin3e233_pass
 lin3e233_train lin3e232_upper lin3e230_cost lin3e230_tight lin3e245_fire lin3e40_l3 lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Lemma frozen_upper3 ka y a b : (3<=ka)%nat ->
 4*a<=4^Z.of_nat (front3 ka) -> 0<=b ->
 let P:=front3 ka in
 thirdGap P (frozen P y a b)<=Z.of_nat y+32*p4 P.
Proof.
 intros K B C P. fold P in B.
 pose proof (regA_PL ka 2 K) as H. change (RegA P) in H.
 destruct (cost_child _ H) as (_ & V & _). destruct H as (R & S0a & _).
 pose proof (lvg3_K ka K) as F. change (PL ka 2) with (front3 ka) in F. fold P in F.
 destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & D & _).
 fold (tollL P) in O,D.
 pose proof (A_big _ R) as U. pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (OGPE_R _ R) as E.
 pose proof (psiE0_R _ R S0a) as T.
 assert (G: Z.of_N (Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P))<=Z.of_nat y+4^Z.of_nat P).
 { apply cap_z;unfold gz;lia. }
 assert (J:0<=128*4^Z.of_nat P*b) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite p4_eq. unfold thirdGap.
 assert (M:Z.of_N (frozen P y a b)<=Z.of_nat y+32*4^Z.of_nat P).
 { unfold frozen. apply cap_z;lia. }
 lia.
Qed.
Import lin3e217_train lin3e218_return lin3e216_five lin3e213_pair.
Lemma extra_space n : (depth n+6<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X). unfold qHigh,level,upperP,Pnx,sizeM,PEof in *. lia.
Qed.
Lemma separate4 n :
 let e:=odd4 n in let ka:=level n in
 2*(10*p4 e+32*p4 (front3 ka))<p4 (fourthSize ka).
Proof.
 intros e ka.
 assert (J:(S (S (S e))<=fourthSize ka)%nat).
 { pose proof (extra_space n). pose proof (proj1 (exit_scale n)).
   unfold e,ka,odd4,fourthSize,even4,depositSize,z3,third,span3,exitSize,
     trainExit,childP,front3,qHigh,Pnx in *. lia. }
 assert (R:(S (S (front3 ka))<=e)%nat) by (unfold e,odd4,even4,ka;lia).
 pose proof (compare_p4 _ _ J) as L. pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (front3 ka)). lia.
Qed.
End lin3e246_frozen.

Module lin3e247_train.
Import lin3e17_val lin3e20_zone lin3e221_loop lin3e233_mark lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e238_cross
 lin3e240_size lin3e241_size lin3e243_rear lin3e245_fire lin3e51_sweepv lin3e197_span lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train
 lin3e107_cfold lin3e190_merge lin3e116_abs lin3e93_sweep.
Local Open Scope nat_scope.
Definition span4 n := odd4 n-2.
Lemma train_scale4 n :
 odd4 n=S (S (span4 n)) /\ scales3 (fourthSize (level n)) (span4 n).
Proof.
 pose proof (fourth_scale n) as (H & A & B).
 unfold span4,scales3,odd4,fourthSize,even4,Pnx in *. lia.
Qed.
Lemma tail4 n b r : lin3e243_rear.far3 n b r=objsV [lastObj (span4 n) b] r.
Proof.
 unfold lin3e243_rear.far3,lin3e197_span.behind,lastObj. rewrite (proj1 (train_scale4 n)).
 replace (S (S (span4 n))-1) with (S (span4 n)) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S (span4 n))). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S (span4 n))))) with (6*Lp (S (span4 n))) by lia.
 reflexivity.
Qed.
End lin3e247_train.

Module lin3e250_gaps.
Import lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e11_inv lin3e20_zone lin3e30_lv2 lin3e34_tr lin3e38_up lin3e223_place lin3e236_deposit
 lin3e243_place lin3e245_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition reset3 ka d rs a : lst :=
 (removelast (newLv (KR (front3 ka)) d rs),(a-2)%N,None,None).
Lemma gaps_reset3 ka d rs u x Bs a Rt :
 labels3 ka d rs u x Bs ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rt 0inf)=
 [S0]^^(N.to_nat (bigToken u x-2)) *>
 denZ (front3 ka) (zone3 ka (reset3 ka d rs a)) Rt.
Proof.
 intros E. unfold labels3 in E. cbv zeta in E.
 set (P:=front3 ka) in *.
 set (ys:=removelast (newLv (KR P) d rs)) in *.
 assert (J:map Z.of_N (rev Bs)++[Z.of_N a]=Z.of_N (bigToken u x)::
   (map (fun v=>(KR P+6-3*v)%Z) ys++[Z.of_N a])) by (rewrite E;reflexivity).
 destruct (newGs_vals Bs a _ _ J) as (A & B).
 apply N2Z.inj in A.
 rewrite gapsR_new,A,B,map_app,map_map. cbn [map].
 assert (D:map (fun v=>Z.to_N (KR P+6-3*v-2)) ys=gapsOf P ys).
 { unfold gapsOf. apply map_ext. intro v. f_equal. lia. }
 rewrite D. replace (Z.to_N (Z.of_N a-2)) with (a-2)%N by lia.
 change ([S0]^^(N.to_nat (bigToken u x-2)) *> trailR (gapsOf P ys++[(a-2)%N]) (den Rt 0inf)=
    [S0]^^(N.to_nat (bigToken u x-2)) *> denZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt).
 rewrite denZ_cons. reflexivity.
Qed.
End lin3e250_gaps.

Module lin3e250_reset.
Import lin3e11_inv lin3e27_inv lin3e34_tr lin3e39_link lin3e39_inst lin3e228_free lin3e236_deposit lin3e238_guard lin3e40_l3 lin3e40_lvg lin3e38_lvl
 lin3e244_cap lin3e245_last lin3e250_gaps lin3e38_up.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem reset3_ok ka d st a :
 let st':=reset3 ka d (rsOf st) a in
 3<=ka -> aligned3 ka d st -> fits3 ka d st -> allows3 ka (scG lam3 (kap3K ka) d) ->
 (B0of (front3 ka) (M3K ka)<=Z.of_N (a-2))%Z ->
 aligned3 ka (scG lam3 (kap3K ka) d) st' /\
 length (rsOf st')=length (rsOf st) /\ hasSpace st'.
Proof.
 intros st' K [[T _] H] F N B.
 pose proof (lvg3_K ka K) as A. change (PL ka 2) with (front3 ka) in A.
 pose proof (crossG_core _ _ _ _ _ _ _ _ _ _ _ A (rsOf st) d 4096%N T H
   F (N.le_refl _)) as P.
 cbv zeta in P. rewrite <- (newLv_eq _ _ eq_refl) in P.
 destruct P as (_ & V & L & _ & _ & _ & _ & _ & _ & tl & E).
 split.
 - apply (align3 _ _ _ N).
   + split;[|exact B]. unfold st',reset3. cbn [fst].
     rewrite removelast_firstn_len. apply TrGL_firstn. exact V.
   + unfold st',reset3. cbn [rsOf fst]. rewrite E. apply hd_removelast.
 - split;[|exact I]. unfold st',reset3. cbn [rsOf fst]. rewrite removelast_length,L. lia.
Qed.
End lin3e250_reset.

Module lin3e251_deposit.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone lin3e34_tr lin3e40_l3 lin3e238_cross lin3e241_size lin3e221_loop lin3e243_place lin3e245_cross
 lin3e245_fire lin3e246_frozen lin3e232_psi lin3e236_deposit lin3e229_hit lin3e223_place lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition front4 ka := Pnx (front3 ka).
Lemma large4 ka x g rho m s inc :
 (3<=ka)%nat -> fired4 ka x g rho m s inc ->
 2*hitValue (front3 ka) x (Z.of_N g)<=5*4^Z.of_nat (even4 ka) ->
 p4 (fourthSize ka)<=2*psi (FO (fourthSize ka) tE) s.
Proof.
 intros K (_ & _ & E & _) B.
 assert (H:(3<=front3 ka)%nat) by (unfold front3,Pnx;lia).
 pose proof (psi_lower (front3 ka) (height3 ka x-(Z.of_N g-4)) H
    ltac:(rewrite p4_eq;exact B)) as L.
 rewrite <-E in L. fold (fourthSize ka) in L. lia.
Qed.
Lemma fourth_room n x g rho m s inc :
 let ka:=level n in let a:=deposit s m inc in
 fired4 ka x g rho m s inc ->
 2*hitValue (front3 ka) x (Z.of_N g)<=5*4^Z.of_nat (even4 ka) ->
 p4 (fourthSize ka)<=2*Z.of_N (a-2) /\
 p4 (odd4 n)<=Z.of_nat (N.to_nat a) /\
 B0of (front3 ka) (M3K ka)<=Z.of_N (a-2).
Proof.
 intros ka a H B. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (large4 _ _ _ _ _ _ _ K H B) as D.
 assert (U:p4 (fourthSize ka)<=2*Z.of_N (a-2)) by
   (unfold psi in D; unfold a,deposit,bigToken;lia).
 pose proof (separate4 n) as J. cbv zeta in J. fold ka in J. pose proof (four_pos (front3 ka)).
 assert (Y:p4 (odd4 n)<=Z.of_nat (N.to_nat a)) by lia.
 split;[exact U|]. split;[exact Y|].
 pose proof (front_room n _ Y) as F.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N in F by lia. exact F.
Qed.
End lin3e251_deposit.

Module lin3e271_full.
Import lin3e9_unit lin3e9_inv lin3e38_lvl lin3e41_tow lin3e227_upper lin3e27_merge lin3e229_hit lin3e251_deposit.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Definition train_cost P b c :=
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Lemma train_price d b c :
 LvD d -> 0<=b -> 0<=c ->
 Z.of_N (train_cost (dP d) b c)=hitCost (dP d) b c.
Proof.
 intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _) B C.
 set (P:=dP d) in *. fold (tollL P) in A,D.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold train_cost,gz,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Lemma front_eq ka : front4 ka=PL ka 3. Proof. reflexivity. Qed.
Local Opaque PL AP mZ KR tollL OGc hitValue hitCost lin3e40_w4.c4h lin3e39_inst.cT lin3e39_inst.kapT lin3e39_inst.lamT lin3e39_link.scG train_cost.
End lin3e271_full.

Module lin3e302_slope.
Import lin3e27_geo lin3e39_link.
Local Open Scope Z_scope.
Definition slope l A F :=
 let m:=muL l in let L:=lamNext l in
 let c:=(A+1+4*l)*m^2 in let b:=l*m^3 in
 (L-1)*2*F*(A*b-c)+b+c+L*(4*m-A*m^2).
Lemma difference l k K U A O E Z0 C D F p J V B :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 X 1-X 0+lamNext l*(Y 1-Y 0)=15*slope l A F.
Proof.
 intros X Y. unfold X,Y,slope,EXG,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG.
 ring.
Qed.
Definition spread l := (4*l+1)*(l*muL l+1).
Lemma shift_const l k x :
 (lamNext l-1)*x+tauG l k=spread l*vL l k x.
Proof. unfold spread,lamNext,vL,tauG,T4G,rcG,scG,reG,muL. ring. Qed.
Lemma cancel L t G r x e a b c k w :
 L*15*(G-4)=a*(x-t)+L*e ->
 15*r=15*G+(b+c*x) ->
 15*k=(1-L)*(60+e+b)+(a+c)*t ->
 a+L*c=15*w ->
 L*vL L k r=w*((L-1)*x+t).
Proof.
 intros S0 R K W. unfold vL.
 apply (Z.mul_reg_l _ _ 15);[lia|].
 replace (15*(L*((L-1)*r+k))) with (L*((L-1)*(15*r)+15*k)) by ring.
 rewrite R,K.
 replace (15*(w*((L-1)*x+t))) with (15*w*((L-1)*x+t)) by ring.
 rewrite <-W.
 replace (L*((L-1)*(15*G+(b+c*x))+((1-L)*(60+e+b)+(a+c)*t)))
   with ((L-1)*(L*15*(G-4))+L*((L-1)*(60+b+c*x)+((1-L)*(60+e+b)+(a+c)*t))) by ring.
 rewrite S0. ring.
Qed.
End lin3e302_slope.
