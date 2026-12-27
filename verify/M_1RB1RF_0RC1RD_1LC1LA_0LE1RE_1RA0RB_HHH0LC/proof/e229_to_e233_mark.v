(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate
 e116_to_e208_marker e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e229_to_e549_four
 e22_to_e122_dig e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e82_to_e456_cap e84_to_zq_form
 e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3e229_hit lin3e229_window.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e229_test.
Import lin3e27_merge lin3e9_unit lin3e9_inv lin3e28_cert lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e227_upper lin3e229_window
 lin3e229_hit lin3e229_facts.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma priced_gap ka b c :
 (3<=ka)%nat -> 0<=b -> 0<=c ->
 let P:=upperP ka in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.of_N (Z.to_N (gz G+4*c-KR P-tollL P))=hitCost P b c.
Proof.
 intros K B C P G. pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _).
 fold (tollL P) in A,D.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold gz,G,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Definition passesU ka k d st :=
 match st with
 | (_,_,Some g,Some _) =>
 let Y:=hitValue (upperP ka) (highLast ka d st) (Z.of_N g) in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (qHigh ka) /\
 winC (qHigh ka) (ka+5) (ka+6) k (Z.to_N Y mod 4^N.of_nat (S (ka+6)))=true
 | _ => False end.
Lemma testU ka k b c d g : (3<=ka)%nat -> lifts ka k ->
 boundedU ka b -> boundedU ka c -> boundedU ka d -> b<=d ->
 g=hitCost (upperP ka) b c ->
 let Y:=hitValue (upperP ka) d g in
 0<=Y /\ 2*Y<=5*4^Z.of_nat (qHigh ka) /\
 winC (qHigh ka) (ka+5) (ka+6) k (Z.to_N Y mod 4^N.of_nat (S (ka+6)))=true.
Proof.
 intros K W (B & B0 & _) (C & C0 & C1) (_ & _ & D1) L ->.
 cbv zeta. rewrite hit_closed by exact (regP2 ka K).
 destruct (hit_band _ _ _ _ (regP2 ka K) (conj B0 L) C0 C1 D1) as (T & U).
 exact (conj T (conj U (lifted_window _ _ _ T W (hit_mod _ _ _ _ K B C)))).
Qed.
End lin3e229_test.

Module lin3e230_tight.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e27_merge lin3e9_unit lin3e9_inv lin3m2_ahalf lin3e27_law lin3e221_loop lin3e223_place lin3e226_space
 lin3e42_fast lin3e34_tr lin3e227_upper lin3e228_free lin3e229_facts lin3e19_cert lin3e230_cost lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition frozen P y a b :=
 let g:=Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P) in
 Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psi (FE (2*S P+2) tE) 0)
    -Z.of_nat (cOv (2*S P+2))).
Lemma no_loss z : z<=Z.of_N (Z.to_N z).
Proof. destruct (Z_le_dec 0 z);[rewrite Z2N.id by lia;lia|lia]. Qed.
Lemma frozen_room n y a b :
 p4 (exitSize n)<=Z.of_nat y -> 0<=a -> boundedU (level n) b ->
 let P:=upperP (level n) in
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros Y A (_ & _ & D) P. fold P in D.
 assert (H:RegA P) by exact (regA_PL (level n) 1 ltac:(unfold level;lia)).
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 pose proof (exit_reserve _ _ Y) as E. cbv zeta in E. fold P in E.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
Definition funded ka y (st:lst) :=
 let P:=upperP ka in
 match st with (_,_,Some _,Some gf) =>
 debB (2*P+3)=true /\ 0<=U16' P /\ Z.of_nat y<=2*thirdGap P gf
 | _ => False end.
Local Opaque upperP KR PEc cOv tollL psi lin3e38_up.newLv lin3e224_cross.bigSix debB debc U16'.
Theorem two_funded n y a r s :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 p4 (exitSize n)<=Z.of_nat y -> 0<=a -> UpPre ka r st -> fits ka r st ->
 funded ka y (putL ka s (putL ka r st)).
Proof.
 intros ka st Y A H F.
 destruct (cost_child (upperP ka) (regA_PL ka 1 ltac:(unfold ka,level;lia))) as (D & U & _).
 pose proof (proj1 (high_last ka r st ltac:(unfold ka,level;lia) H F)) as B.
 exact (conj D (conj U (frozen_room n y a _ Y A B))).
Qed.
End lin3e230_tight.

Module lin3e230_fire.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3b2_rle lin3e20_zone lin3e27_merge lin3e20_asc lin3e9_unit lin3e9_inv
 lin3e16_child lin3e20_carry lin3e27_law lin3e223_place lin3e224_cross lin3e38_fin lin3e34_tr lin3e227_upper lin3e229_hit lin3e229_facts lin3e229_test
 lin3e230_cost lin3e230_tight lin3e28_cert lin3e28_carry lin3e17_valb lin3e230_cross lin3e230_enter.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition third ka := S (Pnx (upperP ka)).
Definition fired ka x g rho m s2 inc :=
 let P:=upperP ka in let c:=(2*P+3)%nat in let q:=third ka in
 (s2<=2*LpN q)%N /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 15*psi (FO q tE) s2=CD P-30*FF c*(heightU ka x-(Z.of_N g-4)) /\
 3*(Z.of_N inc+cO q s2)=3*cE (S c) rho+3*(Z.of_N g-4)+2*FF c+12*Z.of_nat c+55.
End lin3e230_fire.

Module lin3e230_loop.
Import lin3r_rules lin3r_round lin3b2_rle lin3e20_zone lin3e20_asc lin3e9_unit lin3e9_inv lin3e222_child lin3e221_blocks lin3e221_loop lin3e223_place
 lin3e223_eight lin3e224_cross lin3e224_rear lin3e227_relay lin3e228_loop lin3e229_facts lin3e229_test lin3e230_cost lin3e230_tight lin3e230_cross
 lin3e230_enter lin3e230_fire.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition relayLeft ka N k i t l :=
 ls (pending ka N k l) (btoks (blocks ka (nextEight i+6) (twoExtra (twoExtra t)))).
End lin3e230_loop.

Module lin3e232_high.
Import lin3e38_lvk lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e223_place lin3e224_cross lin3e34_tr lin3e228_free lin3e228_two lin3e229_hit
 lin3e229_facts lin3e229_test lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition smallWindow ka u (st:lst) :=
 match st with (_,_,Some g,Some _) =>
 4*hitValue (upperP ka) (highLast ka u st) (Z.of_N g)<=p4 (qHigh ka)
 | _ =>False end.
Lemma small_value ka b c d :
 (3<=ka)%nat -> boundedU ka b -> boundedU ka c -> boundedU ka d ->
 4*hitValue (upperP ka) d (hitCost (upperP ka) b c)<=p4 (qHigh ka).
Proof.
 intros K (_ & B & _) (_ & C & _) (_ & _ & D).
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 rewrite (hit_closed _ _ _ _ R),p4_eq.
 unfold qHigh,hitY. set (P:=upperP ka) in *.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R) as A.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
Lemma tight_price ka r s u st :
 (3<=ka)%nat -> trainOnly st ->
 let st1:=putL ka r st in let st2:=putL ka s st1 in
 let b:=highLast ka r st in let c:=highLast ka s st1 in let d:=highLast ka u st2 in
 boundedU ka b -> boundedU ka c -> boundedU ka d -> smallWindow ka u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K T;try contradiction.
 intros st1 st2 b c d B C D.
 pose proof (small_value _ _ _ _ K B C D) as M.
 rewrite <- (priced_gap _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C))) in M. exact M.
Qed.
Lemma high_region P a :
 (5<=P)%nat ->
 4*(a+(4*Z.of_nat (2*S P+2)+8))<=p4 (2*S P+2) ->
 15*5*p4 (S (Pnx P))<=CD P-30*FF (2*P+3)*a.
Proof.
 intros H B. unfold CD,FF. rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q;lia)).
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 assert (Q:5<=Z.of_nat q) by (unfold q;lia).
 set (x:=4^Z.of_nat q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B).
 nia.
Qed.
End lin3e232_high.

Module lin3e233_middle.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e38_lvk lin3e213_train lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e223_place lin3e224_cross
 lin3e229_hit lin3e230_cost lin3e230_cross lin3e230_fire lin3e232_high lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_ceiling P a :
 0<=a+(4*Z.of_nat (2*S P+2)+8) ->
 CD P-30*FF (2*P+3)*a<=88*p4 (S (Pnx P)).
Proof.
 intros B. unfold CD,FF. rewrite p4_eq.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ, (Nat2Z.inj_add q q),!Z.pow_succ_r,Z.pow_add_r by lia.
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 pose proof (Z.pow_nonneg 4 (Z.of_nat q) ltac:(lia)).
 set (x:=4^Z.of_nat q) in *.
 pose proof (Z.mul_nonneg_nonneg _ _ H0 B). nia.
Qed.
Definition atOdd q s G := psi (FO q tE) s-Z.of_N G-p4 (S q)+4*Z.of_nat q+9.
Definition middle q I := p4 q<=2*I /\ I<=2*p4 q.
Theorem fired_middle ka x g rho m s inc gf :
 let P:=upperP ka in let q:=third ka in
 (3<=ka)%nat -> fired ka x g rho m s inc ->
 0<=hitValue P x (Z.of_N g) -> 4*hitValue P x (Z.of_N g)<=p4 (qHigh ka) ->
 0<=thirdGap P gf -> 2*thirdGap P gf<p4 q ->
 middle q (atOdd q s (Z.to_N (thirdGap P gf))).
Proof.
 intros P q K (_ & _ & E & _) A B D F.
 pose proof (proj1 (regP2 _ K)) as R. fold (upperP ka) in R. fold P in R.
 pose proof (high_region P (heightU ka x-(Z.of_N g-4)) ltac:(lia) B) as T.
 pose proof (high_ceiling P (heightU ka x-(Z.of_N g-4)) A) as U.
 fold P q in E. rewrite <- E in T,U. unfold P in T,U. fold (third ka) in T,U. fold q in T,U.
 assert (Q:(5<=q)%nat) by (unfold q,third,Pnx;fold P;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite Z2N.id by exact D. rewrite fourS. clear - T U F Q V D. lia.
Qed.
End lin3e233_middle.

Module lin3e233_word.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e82_word lin3e17_any lin3e15_psi lin3r19_jump lin3r20_jumpc lin3e190_merge lin3e136_gap
 lin3e38_lvk lin3e213_train lin3e9_unit lin3e16_turn lin3e233_middle lin3e232_odd lin3e196_contact lin3e122_dig lin3e65_child lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition firstOdd (q:nat) I : sst := (K1,[0%nat],q,I).
Theorem odd_word q j h s G : (5<=q)%nat ->
 oddHit q j h (shortOdd q s G) -> middle q (atOdd q s G) ->
 exists W, Rep (firstOdd q (atOdd q s G)) W (N.of_nat h) /\
 forall l m r, scene (FO q t1) j l m h r =
 cfgS (firstOdd q (atOdd q s G)) W l m ([S0]^^h *> r).
Proof.
 intros Q (_ & (_ & J) & _ & _ & D) (L & _).
 pose proof (used_psi (FO q t1) j j (or_intror eq_refl) J (N.le_refl _)) as E.
 rewrite N.sub_diag,!psi_t1 in E. unfold shortOdd in D.
 assert (P:psi (FO q tE) j-Z.of_nat h=psi (FO q tE) s-Z.of_N G) by lia.
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold atOdd in L. rewrite fourS in L.
 assert (H:(N.to_nat j<=2*Lp q)%nat).
 { change (j<=2*LpN q)%N in J. rewrite LpN_eq in J. lia. }
 destruct (upper_region q _ H ltac:(rewrite UO_psi by exact H;rewrite N2Nat.id,<-p4_eq,fourS;lia))
   as (W & R & T & X & A).
 apply (f_equal N.of_nat) in A. rewrite !N2Nat.id in A.
 destruct (identify [0%nat] q t1 W eq_refl R T X (or_intror eq_refl)) as (_ & _ & C & M).
 change (phiFN (FO q t1) (stOf q true (idx W))=((2%nat::[0%nat])++dg W++[0%nat],t1)) in C.
 rewrite A in C.
 change (psi (FO q t1) (stOf q true (idx W))=Ew W+lin3e190_merge.bias [0%nat] q t1) in M.
 rewrite A,psi_t1 in M. unfold lin3e190_merge.bias in M.
 change (psi (FO q tE) j-1=Ew W+lin3r20_jumpc.Kc (FO q t1) (regN true)) in M.
 rewrite Kc_hb,<-p4_eq in M.
 exists W. split.
 - split;[intro Z0;rewrite Z0 in T;cbn in T;lia|]. split;[exact T|]. split;[reflexivity|].
   unfold Eh,atOdd. change (hv [0%nat]) with 0. lia.
 - intros l m r. unfold scene. rewrite C. unfold cfgS,firstOdd. rewrite cfgK_P by discriminate. reflexivity.
Qed.
End lin3e233_word.

Module lin3e233_mark.
Import lin3e116_abs lin3e82_word lin3e38_lvk lin3e213_train lin3e216_room lin3e233_middle lin3e233_word lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales3 (q p:nat) := (10<=p /\ p+4<=q /\ q+2<=3*p)%nat.
Definition firstValue I p :=
 4*I+(if Nat.even (bres I) then 4 else 28)-(2*p4 (S (S p))-2).
Lemma spread3 q p : scales3 q p ->
 100*Z.of_nat p<=p4 p /\ 100*Z.of_nat q<=p4 q /\ 256*p4 p<=p4 q.
Proof.
 intros (H & E).
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as J.
 rewrite !fourS in J. split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|].
 split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|lia].
Qed.
Lemma mark3 q p I :
 scales3 q p -> middle q I ->
 vmk (firstOdd q I) (6*lin3e0_fastphi.LpF (S p))=Some (firstOdd (S q) (firstValue I p)).
Proof.
 intros H (A & B).
 destruct (spread3 _ _ H) as (P & Q & U). destruct H as (H & J).
 destruct (bres_spec I) as (a & _ & R).
 set (L:=lval [0%nat] q I).
 assert (W:I<=L<=I+3) by (unfold L,lval;change (hv [0%nat]) with 0;lia).
 set (G:=2*p4 (S (S p))-2).
 assert (Y:48*Z.of_nat q+40<=G) by (unfold G;rewrite !fourS;lia).
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF (S p))=G) by (unfold G;rewrite p4_eq;apply sixLz).
 assert (V: L+8<=p4 (S q)) by (rewrite fourS;lia).
 unfold firstOdd,vmk,firstValue. cbv zeta. fold L G. rewrite E.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Lemma mark3_result q p I : scales3 q p -> middle q I ->
 bres (firstValue I p)=2%nat /\ p4 q<=firstValue I p /\ firstValue I p<=9*p4 q.
Proof.
 intros H (A & B). destruct (spread3 _ _ H) as (P & Q & U).
 unfold firstValue. split.
 - apply bres2. rewrite !fourS.
   destruct (Nat.even (bres I)).
   + replace (- (4*I+4-(2*(4*(4*p4 p))-2))) with (2+(8*p4 p-I-2)*4) by ring.
     rewrite Z_mod_plus_full. reflexivity.
   + replace (- (4*I+28-(2*(4*(4*p4 p))-2))) with (2+(8*p4 p-I-8)*4) by ring.
     rewrite Z_mod_plus_full. reflexivity.
 - destruct H as (H & J). rewrite !fourS. destruct (Nat.even (bres I));lia.
Qed.
End lin3e233_mark.
