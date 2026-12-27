(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e103_to_xv8_ftr e110_to_h08_path e17_to_f74_low
 e184_to_e227_upper e208_to_e371_end e210_to_e221_start e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e232_to_e493_land e234_to_h08_back
 e235_to_e538_residue e246_to_h10_exit e249_end_to_fall e252_to_e391_range e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk
 e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e499_to_e512_hit e52_to_e53_q3 e558_to_h89_step e55_to_e63_step e610_to_h07_all e639_to_h12_origin
 e74_to_e196_spill e84_to_zq_form m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e246_five.
Import lin3e20_zone lin3e228_loop lin3e238_cross lin3e241_size lin3e245_fire lin3e243_range lin3e224_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma window128_long : lin3e228_loop.window 5 113 26 17.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma child_size5 : N.of_nat (fourthSize 5)=1004713%N.
Proof.
 pose proof (proj1 (proj2 size961)) as Q. unfold even4 in Q.
 unfold fourthSize,Pnx. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third
 lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced
 lin3e237_amount.balance3 even4 lin3e221_start.count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 fourthSize.
End lin3e246_five.

Module lin3e248_guard.
Import lin3e213_train lin3e216_room lin3e233_train lin3e241_size lin3e245_fire lin3e247_train lin3e247_paid lin3e246_five lin3e202_five lin3e93_sweep.
Local Open Scope nat_scope.
Lemma cap_power z b g u :
 (b<=2*N.of_nat z)%N -> (g<=N.shiftl 1 b)%N -> u<=N.to_nat g ->
 (Z.of_nat u<=p4 z)%Z.
Proof.
 intros B G U. unfold p4. rewrite Z.shiftl_mul_pow2,Z.mul_1_l by lia.
 rewrite N.shiftl_mul_pow2,N.mul_1_l in G.
 apply N2Z.inj_le in G. rewrite N2Z.inj_pow in G.
 eapply Z.le_trans with (m:=(2^Z.of_N b)%Z);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Lemma fifth_size :
 N.of_nat (size5 (fourthSize 5) (span4 1))=1966261%N.
Proof.
 pose proof child_size5. pose proof (proj2 (proj2 size961)).
 unfold size5,span4,z3. lia.
Qed.
Lemma fifth_space g : (16*p4 (odd4 1)<=Z.of_nat g)%Z -> g<=N.to_nat lin3zq_rear.cap5 ->
 (2*p4 (span4 1)<=Z.of_nat g<=p4 (z3 (fourthSize 5) (span4 1)))%Z.
Proof.
 intros L U. split.
 - pose proof (compare_p4 (span4 1) (odd4 1) (Nat.le_sub_l _ _)).
   pose proof (four_pos (odd4 1)). clear - L H H0. lia.
 - exact (cap_power (z3 (fourthSize 5) (span4 1)) 2100000%N lin3zq_rear.cap5 g ltac:(pose proof fifth_size as E;unfold size5 in E;clear - E;lia)
     (N.le_refl _) U).
Qed.
End lin3e248_guard.

Module lin3e249_size.
Import lin3e213_train lin3e216_room lin3e245_fire lin3e247_train lin3e247_paid lin3e249_guard lin3e249_room lin3e240_guard lin3e248_guard.
Local Open Scope nat_scope.
Definition lastV := N.to_nat 1022326.
Definition level5child := size5 (fourthSize 5) (span4 1).
Lemma lastV_eq : lin3e53_e3.e3_P=S lastV.
Proof. unfold lastV,lin3e53_e3.e3_P. lia. Qed.
Lemma last_separation q p : 10<=p -> p+5<=q<=2*p -> scales5 q p.
Proof.
 intros P K. split;[unfold scales4;lia|].
 pose proof (compare_p4 (S (S (S (S (S p))))) q ltac:(lia)) as G.
 rewrite !fourS in G. lia.
Qed.
Lemma last_scale : scales5 level5child lastV.
Proof.
 pose proof fifth_size as H. unfold level5child,lastV. apply last_separation;lia.
Qed.
Lemma final_size5 : N.of_nat (final5 (lastV+level5child))=2988589%N.
Proof.
 pose proof fifth_size as H. unfold final5,level5child,lastV. lia.
Qed.
End lin3e249_size.

Module lin3e251_size.
Import lin3e224_class lin3e241_size lin3e216_room lin3e243_place lin3e228_loop lin3e243_affine lin3e221_start lin3e137_cnt lin3e210_six lin3e243_range
 lin3e244_loop lin3e244_five lin3e245_fire lin3e38_up lin3e251_deposit lin3e249_room lin3e249_size lin3e246_five lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition scale256 := lastV+level5child.
Lemma size256 : N.of_nat scale256=2988587%N.
Proof. pose proof final_size5 as F. unfold final5 in F. unfold scale256. lia. Qed.
Lemma gap256 : front4 5+5<=scale256 /\ odd4 1<=scale256.
Proof.
 pose proof size256. pose proof child_size5. pose proof (proj2 (proj2 size961)).
 change (S (front4 5)) with (fourthSize 5) in *.
 unfold fourthSize in H0. unfold front4. lia.
Qed.
Lemma start256 a : (p4 scale256<=Z.of_N (a-2))%Z ->
 (p4 scale256<=Z.of_nat (N.to_nat a) /\ p4 (odd4 1)<=Z.of_nat (N.to_nat a))%Z.
Proof. intro H. pose proof (compare_p4 _ _ (proj2 gap256)). lia. Qed.
Lemma both_length ka r y : List.length (rsOf (both3 ka r y))=2.
Proof.
 destruct (two_shapes ka r 2 (post3 ka (shift3 ka 1 r) y) I) as (_ & _ & _ & _ & Len).
 exact Len.
Qed.
Lemma room1024 : 1024<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window256 : window 5 241 58 17.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
End lin3e251_size.

Module lin3e253_link.
Import lin3r_rules lin3e227_relay lin3e236_fresh lin3e241_size lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window
 lin3e244_loop lin3e245_window lin3e251_loaded lin3e251_loop lin3e253_space lin3e253_transfer lin3e253_offer lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Linked4 n N k i t m l Rt r h u rs y v st c :=
 let ka:=level n in
 rs<>[] /\ (p4 (odd4 n)<=Z.of_nat y)%Z /\ syncedAt ka rs y v /\ pre4 ka st /\
 Stack3 n N k i t m l (tail4 ka st Rt) r h u (freshL rs y) c.
Theorem linked_step4 n N k i t m l Rt r h u rs y v st c j w w' st' :
 let ka:=level n in let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> acts4 ka v st st' -> pre4 ka st' ->
 Linked4 n N k i t m l Rt r h u rs y v st c ->
 length xs=2+length rs /\
 exists a dst, c -[tm]->+ dst /\
 Linked4 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
  (8+m) l Rt r h (4+u) xs a (update4 ka v) st' dst.
Proof.
 intros ka z d xs E Q W W' J V A L D Act Pre (R & Y & Sync & _ & H).
 pose proof (offer_advance ka r h u rs y v st st' Rt ltac:(unfold ka,level;lia)
    R (proj1 H) D (proj1 (proj2 H)) Sync Act) as O.
 destruct (block128 n N k i t m l _ r h u rs y c j w w' _
    E Q W W' J V A L D Y O H)
    as (Len & R' & b & dst & (-> & S0) & _ & B & Run & Next).
 fold ka z d xs in Len. split;[exact Len|].
 exists (N.to_nat b). exists dst. split;[exact Run|].
 split;[intro P;rewrite P in Len;discriminate|].
 exact (conj B (conj S0 (conj Pre Next))).
Qed.
End lin3e253_link.

Module lin3e253_merge.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e27_merge lin3e30_carry lin3e34_tr lin3e38_up lin3e227_upper
 lin3e251_deposit lin3e40_lvg lin3e40_w4 lin3e38_lvl lin3e253_space lin3e252_class.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition advance4 ka d (st:lst) : lst :=
 let '(rs,G,a,b):=st in let P:=front4 ka in
 let l:=newLv (KR P) d rs in let x:=last l 0 in
 match a with
 | None => (l,six4 ka,Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g =>
   let A:=128*4^Z.of_nat P in let q:=(2*S P+2)%nat in
   (removelast l,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)-Z.of_nat (cOv q))))
 end.
Lemma merge4 ka h r X :
 (3<=ka)%nat -> pre4 ka (waiting4 ka h) -> allows4 ka r ->
 AscV (front4 ka) (Z.of_N X) r (zone4 ka (waiting4 ka h)) X
    (zone4 ka (advance4 ka r (waiting4 ka h))) /\
 pre4 ka (advance4 ka r (waiting4 ka h)).
Proof.
 intros K U (F & C).
 pose proof (lvg4_K ka K) as V.
 change (PL ka 3) with (front4 ka) in V.
 destruct (lvG_merge _ _ _ _ _ _ _ _ _ _ _ V (Z.of_N X) r [] (N.of_nat h) []
   U F C) as (A & B & _).
 rewrite N2Z.id in A. exact (conj A B).
Qed.
End lin3e253_merge.

Module lin3e253_wait.
Import lin3e224_class lin3e228_loop lin3e243_range lin3e245_fire lin3e251_deposit lin3e246_five lin3e251_size lin3e253_space lin3e253_merge
 lin3e252_class lin3e253_offer.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wait_step ka b v : 3<=ka -> allows4 ka v -> pre4 ka (waiting4 ka b) ->
 acts4 ka v (waiting4 ka b) (advance4 ka v (waiting4 ka b)) /\
 pre4 ka (advance4 ka v (waiting4 ka b)).
Proof.
 intros K H P. split.
 - intro X. exact (proj1 (merge4 ka b v X K P H)).
 - exact (proj2 (merge4 ka b v 0%N K P H)).
Qed.
Lemma double256 : front4 5+front4 5+6<=scale256.
Proof.
 pose proof size256. pose proof child_size5.
 unfold fourthSize in H0. unfold front4. lia.
Qed.
Lemma window384 : window 5 369 90 17.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
End lin3e253_wait.

Module lin3e254_cap.
Import lin3e27_geo lin3e34_tr lin3e38_up lin3e252_class lin3e39_inst lin3e39_link lin3e40_w4 lin3e254_affine lin3e253_space lin3e254_series.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma shift_add4 ka n m r :
 vL (lamT 2) ((kapT ka 2)) (shift4 ka (m+n) r)=
 (lamT 2)^Z.of_nat m*vL (lamT 2) ((kapT ka 2)) (shift4 ka n r).
Proof.
 induction m as [|m IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL (lamT 2) ((kapT ka 2)) (scG (lamT 2) ((kapT ka 2)) (shift4 ka (m+n) r)) =
     (lamT 2)^Z.of_nat (S m)*vL (lamT 2) ((kapT ka 2)) (shift4 ka n r)).
   rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma series_cap4 ka r h n rs :
 series4 ka r h -> (length rs+n<=h)%nat ->
 capS (lamT 2) ((kapT ka 2)) (M4K ka) (shift4 ka n r) rs.
Proof.
 intros S0a L. set (m:=length rs) in *.
 pose proof (proj2 (S0a _ L)) as C.
 pose proof (proj2 (proj2 (proj1 (S0a n ltac:(lia))))) as A.
 unfold capS in C |- *. cbn [length] in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 rewrite shift_add4 in C.
 fold m. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;
   [apply Z.pow_nonneg;pose proof (lamT_ge 2);lia|exact C]].
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia. apply Z.mul_le_mono_nonneg_r;[exact A|].
 apply Z.pow_le_mono_l. split;vm_compute;discriminate.
Qed.
Definition aligned4 ka d st :=
 pre4 ka st /\ First (ka+9) (c4h ka) (lamT 2) ((kapT ka 2)) (lo4K ka) d (rsOf st).
Lemma align4 ka d st :
 allows4 ka (scG (lamT 2) ((kapT ka 2)) d) ->
 pre4 ka st -> (match rsOf st with []=>True | x::_=>x=d end) ->
 aligned4 ka (scG (lamT 2) ((kapT ka 2)) d) st.
Proof.
 intros ((M & B & V) & _) P H. split;[exact P|].
 split;[exact M|]. split;[exact B|].
 destruct (rsOf st) as [|x tl];[exact V|]. rewrite H. reflexivity.
Qed.
End lin3e254_cap.

Module lin3e254_move.
Import lin3r_round lin3e30_carry lin3e34_tr lin3e228_free lin3e38_lvl lin3e38_up lin3e251_deposit lin3e39_inst lin3e40_w4 lin3e254_affine
 lin3e253_space lin3e253_merge lin3e253_offer lin3e254_series lin3e38_inv lin3e40_chk lin3e254_cap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma open_zone4 ka d st X :
 hasSpace st -> capS (lamT 2) ((kapT ka 2)) (M4K ka) d (rsOf st) ->
 upP (front4 ka) (lamT 2) ((kapT ka 2)) (M4K ka) (fun _ _ _ => None) 0 0 0
 (Z.of_N X) d (Some st) []=Some (X,advance4 ka d st,[]).
Proof.
 intros H C. assert (E:capSb (lamT 2) ((kapT ka 2)) (M4K ka) d (rsOf st)=true)
   by (apply Z.leb_le;exact C).
 destruct st as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (capSb (lamT 2) ((kapT ka 2)) (M4K ka) d rs=true) in E;
   unfold upP,upL;cbv zeta;rewrite E,N2Z.id;reflexivity.
Qed.
Theorem next_zone4 ka r h n st :
 let d:=shift4 ka n r in let st':=advance4 ka d st in
 (3<=ka)%nat -> series4 ka r h -> (S n<=h)%nat -> (length (rsOf st)+n<=h)%nat ->
 aligned4 ka d st -> hasSpace st ->
 aligned4 ka (shift4 ka (S n) r) st' /\
 acts4 ka d st st'.
Proof.
 intros d st' K F J L A H.
 pose proof (lvg4_K ka K) as V. change (PL ka 3) with (front4 ka) in V.
 pose proof (series_cap4 ka r h n (rsOf st) F L) as C.
 assert (U:forall X:N,
   AscV (front4 ka) (Z.of_N X) d (zone4 ka st) X (zone4 ka st') /\
   pre4 ka st' /\ match rsOf st' with []=>True | x::_=>x=d end).
 { intro X. exact (upPG_ok _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      V ltac:(intros;discriminate) _ _ _ _ _ _ _
      (open_zone4 ka d st X H C) A). }
 destruct (U 0%N) as (_ & B & M).
 split;[exact (align4 ka d st' (F _ J) B M)|intro X;exact (proj1 (U X))].
Qed.
End lin3e254_move.

Module lin3e254_loop.
Import lin3r_rules lin3e227_relay lin3e228_free lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e245_window lin3e38_up
 lin3e251_loaded lin3e251_loop lin3e254_affine lin3e253_space lin3e253_merge lin3e253_link lin3e254_series lin3e254_cap lin3e254_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Stack4 n N k i t m l Rt r h u rs y v H b st c :=
 let ka:=level n in let w:=shift4 ka b v in
 series4 ka v H /\ aligned4 ka w st /\ Linked4 n N k i t m l Rt r h u rs y w st c.
Theorem stack4_step n N k i t m l Rt r h u rs y v H b st c j w w' :
 let ka:=level n in let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in let st':=advance4 ka (shift4 ka b v) st in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> S b<=H -> length (rsOf st)+b<=H -> hasSpace st ->
 Stack4 n N k i t m l Rt r h u rs y v H b st c ->
 length xs=2+length rs /\
 exists a dst, c -[tm]->+ dst /\
 Stack4 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
  (8+m) l Rt r h (4+u) xs a v H (S b) st' dst.
Proof.
 intros ka z d xs st' E Q W W' J V A L D U F Free (S0 & Al & Link).
 destruct (next_zone4 ka v H b st ltac:(unfold ka,level;lia) S0 U F Al Free)
   as (Al' & Act).
 destruct (linked_step4 n N k i t m l Rt r h u rs y (shift4 ka b v) st c j w w' st'
   E Q W W' J V A L D Act (proj1 Al') Link)
   as (Len & a & dst & Run & Next).
 split;[exact Len|]. exists a,dst. exact (conj Run (conj S0 (conj Al' Next))).
Qed.
Definition frozen4 ka v g := advance4 ka v (waiting4 ka g).
Definition full4 ka v g := advance4 ka (shift4 ka 1 v) (frozen4 ka v g).
Lemma frozen_shape ka v g :
 rsOf (frozen4 ka v g)=[] /\ hasSpace (frozen4 ka v g).
Proof. split;[reflexivity|exact I]. Qed.
Lemma full_shape ka v g :
 length (rsOf (full4 ka v g))=1 /\ ~hasSpace (full4 ka v g).
Proof. split;[reflexivity|exact (fun H=>H)]. Qed.
End lin3e254_loop.

Module lin3e254_enter.
Import lin3e224_class lin3e221_loop lin3e228_loop lin3e243_range lin3e253_transfer lin3e253_link lin3e254_series lin3e254_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma frozen_start n N k i t m l Rt r h u xs a v H g c :
 1<=H -> series4 (level n) v H ->
 Linked4 n N k i t m l Rt r h u xs a (update4 (level n) v) (frozen4 (level n) v g) c ->
 Stack4 n N k i t m l Rt r h u xs a v H 1 (frozen4 (level n) v g) c.
Proof.
 intros D F J. split;[exact F|]. split;[|exact J].
 split;[exact (proj1 (proj2 (proj2 (proj2 J))))|].
 rewrite (proj1 (frozen_shape _ _ _)). exact (proj1 (F 1 D)).
Qed.
Lemma window512 : window 5 497 122 18.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
End lin3e254_enter.

Module lin3e256_join.
Import lin3e27_geo lin3e236_fresh lin3e41_tow lin3e41_fin lin3e39_inst lin3e227_upper lin3e255_tick lin3e38_up lin3e237_affine lin3e243_place
 lin3e244_cap lin3e41_cyc.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition specs ka w := [root ka (ka+5) (ka+6) w;d3K ka 0 0 0].
Local Opaque kapT lamT lin3e20_zone.Pnx lin3e35_kap.PK lin3e34_tr.InvL vL lin3e39_link.kapN lamNext lam2 lin3e38_k2.kap2K lin3e39_link.phiG
 lin3e39_link.Sh0G.
Lemma ready_link ka w rs y r st :
 rs<>[] -> UpInv ka (freshL rs y) -> pre3 ka st ->
 synced ka (last rs 0) (Z.of_nat (y-2)) ->
 15*r=signed3 ka (last rs 0) (Z.of_nat (y-2)) ->
 aligned3 ka r st ->
 0<=vL lam3 (kap3K ka) r ->
 TInv (specs ka w) [freshL rs y;st].
Proof.
 intros Ne U V Sync E (_ & C & B & H) F.
 split;[exact U|]. split.
 2:{ split.
     - exact V.
     - split;exact I. }
 rewrite lam3_eq,kap3K_eq,kapLv_unf in H,F.
 exists r. split.
 2:{ destruct (rsOf st);[exact I|exact H]. }
 refine (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ U Ne _).
 replace (Z.of_nat (y-2)) with (Z.of_N (N.of_nat (y-2))) in Sync,E by lia.
 split;[exact Sync|]. split;[exact E|]. split;[exact C|]. split;[exact B|exact F].
Qed.
End lin3e256_join.

Module lin3e262_exact.
Import lin3e39_inst lin3e41_tow lin3e27_geo lin3e39_link lin3e41_cyc lin3e261_last lin3e257_div lin3e259_origin.
Local Open Scope Z_scope.
Lemma phi_mod l k K U A O P E V D F T W R x :
 (exists b, D=15*b) ->
 (15 | phiG l k K U A O P E V D F T W R x).
Proof.
 intros (b & ->). unfold phiG,EBG,Psi15G.
 match goal with |- (15 | 15 * ?y - (15*b-30*F*?a-15*T+15*W)) =>
    exists (y-b+2*F*a+T-W); ring end.
Qed.
Theorem link_exact d x G :
 (15*Z.of_N G+linkPhi d x) mod 15=0.
Proof.
 unfold linkPhi. cbv zeta.
 destruct (divisors (dP d)) as (b & _ & B & _).
 rewrite Z.mod_divide by lia. apply Z.divide_add_r.
 - exists (Z.of_N G). ring.
 - apply phi_mod. exists b. exact B.
Qed.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi kapN lamNext phiG EXG vL.
End lin3e262_exact.

Module lin3e262_seed.
Import lin3e41_tow lin3e41_fin lin3e255_tick lin3e257_measured.
Local Open Scope Z_scope.
Definition middle ka w := d3K ka (ka+7) (ka+8) w.
Definition highD ka := d4K ka 0 0 0.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi lin3e39_link.kapN lin3e27_geo.lamNext
 lin3e39_link.phiG lin3e39_link.EXG lin3e27_geo.vL lin3e34_tr.MRof.
End lin3e262_seed.

Module lin3e274_five.
Import lin3e251_deposit lin3e251_size lin3e246_five lin3e245_fire.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma enough_scale : front4 5+front4 5+7<=scale256.
Proof.
 pose proof size256. pose proof child_size5.
 unfold fourthSize in H0. unfold front4. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e221_start.count5 scale256 front4 lin3e93_sweep.p4.
End lin3e274_five.

Module lin3e275_five.
Import lin3e20_zone lin3e251_deposit lin3e251_size lin3e246_five lin3e245_fire.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma last_separation5 : scale256+3<=Pnx (front4 5).
Proof.
 pose proof size256. pose proof child_size5.
 unfold fourthSize in H0. unfold front4. unfold Pnx at 1. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e221_start.count5 scale256 front4 lin3e93_sweep.p4.
End lin3e275_five.

Module lin3e291_join.
Import lin3e41_tow lin3e38_up lin3e41_cyc lin3e259_origin lin3e236_fresh lin3e39_inst lin3e262_seed lin3e262_exact lin3e254_cap lin3e253_transfer
 lin3e252_class lin3e252_link lin3e243_place.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi lin3e39_link.kapN lin3e27_geo.lamNext
 lin3e39_link.phiG lin3e39_link.EXG lin3e27_geo.vL.
Lemma fresh_equation d x G v :
 (15*Z.of_N G+linkPhi d x)/15=v ->
 15*v=15*Z.of_N G+linkPhi d x.
Proof.
 intros <-. symmetry. apply Z.div_exact;[lia|exact (link_exact d x G)].
Qed.
Lemma fresh_middle ka w xs y v st :
 xs<>[] -> pre3 ka (freshL xs y) -> syncedAt ka xs y v ->
 allows4 ka v -> aligned4 ka v st ->
 TInv [middle ka w;highD ka] [freshL xs y;st].
Proof.
 intros Ne P (H & E) ((_ & _ & V) & _) (U & C & B & F).
 split;[exact P|]. split;[|exact (conj U (conj I I))].
 rewrite lam4_eq,kap4_eq,kapLv_unf in F,V.
 exists v. split.
 2:{ destruct (rsOf st);[exact I|exact F]. }
 refine (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ P Ne _).
 replace (Z.of_nat (y-2)) with (Z.of_N (N.of_nat (y-2))) in H,E by lia.
 split;[exact H|]. split.
 - exact (fresh_equation (middle ka w) (last xs 0) (N.of_nat (y-2)) v E).
 - exact (conj C (conj B V)).
Qed.
End lin3e291_join.

Module lin3e673_left.
Import lin3e103_asc lin3r_round lin3b2_rle lin3s3_ret lin3e13_turn lin3e526_path lin3e16_res lin3e96_ind lin3e76_res.
Local Open Scope nat_scope.
Lemma finite_stack l K : FinS l -> FinS (ls l K).
Proof.
 intros [L ->]. exists (lin3s3_ret.stackN (map N.of_nat K) ++ L).
 rewrite lin3s3_ret.stackN_den,map_map. f_equal.
 rewrite <-(map_id K) at 1. apply map_ext. intro a. symmetry. apply Nat2N.id.
Qed.
Lemma finite_reserve l chunks : FinS l -> FinS (resN l chunks).
Proof.
 intro H. induction chunks as [|[n W] t IH];[exact H|].
 cbn [resN]. unfold resL. apply finite_stack.
 destruct IH as [L ->]. exists ((S0,2%N)::(S1,N.of_nat n)::L).
 unfold lin3r_round.base. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Lemma finite_left n Fb Q : FinS (freeLeft n Fb Q).
Proof.
 assert (L:FinS (Lres (S n) Fb)).
 { unfold Lres. destruct (Nat.even (S n)).
   - unfold LOd,LO. apply finite_stack,finite_stack. exists (@nil run). reflexivity.
   - unfold LE,lin3e55_chk.LAZ. apply finite_stack,finite_stack,finite_stack.
     exists (@nil run). reflexivity. }
 unfold freeLeft. destruct (Q <? _);apply FinS_ls;apply finite_reserve;exact L.
Qed.
End lin3e673_left.

Module lin3h81_walk.
Import lin3e103_asc lin3e221_loop lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e20_zone lin3e223_place lin3e661_stack lin3e672_lean
 lin3e673_left lin3e673_carry lin3e96_ind lin3e76_res lin3e368_origin lin3e360_open lin3h05_origin lin3h07_shift lin3h07_all lin3h12_origin.
Local Open Scope nat_scope.
Local Opaque lin3e525_bridge.freeAt upperP.
Lemma finite_leftO o n Fb Q : FinS (freeLeftO o n Fb Q).
Proof.
 assert (L:FinS (Lres (S n) Fb)).
 { unfold Lres. destruct (Nat.even (S n)).
   - unfold LOd,LO. apply finite_stack,finite_stack. exists (@nil run). reflexivity.
   - unfold LE,lin3e55_chk.LAZ. apply finite_stack,finite_stack,finite_stack.
     exists (@nil run). reflexivity. }
 unfold freeLeftO,from_index,restAt. destruct (Q <? _);apply FinS_ls;apply finite_reserve;exact L.
Qed.
Local Opaque freeAtO.
Theorem free_walkO o n Fb R Q z c T post :
 let k:=level n in
 (Q<first_dateO o k -> origin o<=Q) -> roomAtO o n Q -> freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k Young Room H W.
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_leftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_roomO o n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    Young Room C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
Theorem walk_paidO o n Fb Q depth z R c C x w paid pre post B T :
 let k:=level n in let P:=upperP k in let r:=atDateO o k Q in
 (Q<first_dateO o k -> origin o<=Q) -> roomAtO o n Q -> freeAtO o n Fb R Q z c ->
 repaid depth P r z C x w paid ->
 runsZ C w R=runsZ C pre B -> walks C x pre B post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) (paid++post) dst.
Proof.
 intros k P r Young Room H Pay E W.
 assert (U:walks C x w R post T).
 { intros X G s m A F V l L. unfold Arr,denZ at 1. rewrite E. exact (W X G s m A F V l L). }
 exact (free_walkO _ _ _ _ _ _ _ _ _ Young Room H (stack_walk _ _ _ _ _ _ _ _ _ _ _ Pay U)).
Qed.
End lin3h81_walk.
