(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e115_to_e362_gate e12_to_e17_bval e17_to_f74_low
 e184_to_e227_upper e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e229_to_e549_four e232_to_e493_land e26_to_e485_digits
 e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e33_to_e115_p10 e33_to_e36_yz e354_to_e490_anchor e35_to_e702_cancel e36_to_e78_old e39_to_e365_tight
 e493_head_to_word e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e494_range.
Import Individual62 lin3t_round lin3e35_kap lin3e36_res lin3c3_marker lin3e36_resK lin3e89_climb lin3e89_pop lin3e83_law lin3e92_inv lin3e92_crossz
 lin3e484_both lin3e484_pre lin3e9_unit lin3s3_fdesc lin3e486_wipe lin3e115_e2 lin3e486_align lin3e115_entry lin3e92_wok lin3e220_front lin3e493_land.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fits_strip ka : 6<=ka -> fitsK ka (12*ka+4).
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le ka 2). unfold fitsK,i0K,PbK,pK in *. lia.
Qed.
Lemma strip_start ka i : 6<=ka -> i+2<=12*ka ->
 (3<=amount ka i)%Z /\ forall l r,
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J. destruct (le_dec (i+2) (2*ka)) as [I|I].
 { split;[exact (proj1 (amount_full ka i K I))|intros;apply wipe_next;lia]. }
 assert (H:3<=ka) by lia.
 set (b0:=i-i0K ka). set (a:=b0+2).
 assert (E0:i=i0K ka+b0) by (unfold b0,i0K;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 assert (Eq:i+2=i0K ka+a) by (unfold a;lia).
 set (nn:=12*ka+4). pose proof (fits_strip ka K) as F. fold nn in F.
 assert (A:a+2<=nn) by (unfold nn;lia).
 pose proof (tok1_ge ka _ H F b0 ltac:(unfold a in A;lia)) as L.
 pose proof (aligned_amount ka b0 nn H F ltac:(unfold a in A;lia)) as T0.
 rewrite <-E0 in L,T0. split;[lia|]. intros l r.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 destruct (early_data ka (i+2) 2 K ltac:(lia) ltac:(lia)) as (_ & [R _] & C & _).
 assert (Y:i+2=i6K ka b0) by exact Eq.
 assert (V:valOK ka (i+2) 2) by (unfold valOK,hS;destruct (Nat.odd ka);lia).
 rewrite Y in V,C,R.
 destruct (first_gap ka nn b0 H F ltac:(unfold a in A;lia) V C) as (g & G & M).
 change (i6K ka b0) with (i0K ka+a) in R,M.
 change (i4K ka b0) with (i0K ka+b0) in G. rewrite <-E0 in G.
 rewrite Eq. set (v:=Z.to_nat (amount ka i)).
 assert (D:(3<=v /\ Z.of_nat v=amount ka i)%nat) by (unfold v;lia).
 assert (GG:(Z.of_nat (v-2)=Z.of_nat g+roomK ka a)%Z) by (unfold a;lia).
 intros Ktop W0 r0 HK HW HR.
 pose proof (pop_arr ka nn a l Ktop W0 r0 (v-2) g (mk6 *> r) H F A
   HK HW HR GG) as Path.
 rewrite Es,En in Path.
 replace (2*P0K ka+3) with (S (PK ka)) in Path by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Path by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) in Path by lia.
 pose proof (flevel_bOf (S (PK ka)) s (N.of_nat g) ltac:(unfold PK;lia)
    ltac:(fold a in M;lia)) as Step.
 pose proof (proj2 (flevel_spec (S (PK ka)) t1 s (N.of_nat g) (bOf (S (PK ka)) s) l (N.to_nat n) (mk6 *> r)
   (or_intror eq_refl) ltac:(unfold PK;(clear - D L T0 v;lia)) W Step)) as Run.
 replace (S (PK ka)-1) with (PK ka) in Run by (clear - D L T0 v;lia).
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold before_child. rewrite (aligned_amount ka a nn H F A),<-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat g-bOf (S (PK ka)) s)) with (Z.to_nat (remT ka (i0K ka+a) 2)) in Run
   by (fold a in M;(clear - B D GG L M T0 a v;lia)).
 exact Run.
Qed.
End lin3e494_range.

Module lin3e494_front.
Import Individual62 lin3r_rules lin3r_round lin3w_episodes lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e134_tok lin3e484_both lin3e484_pre
 lin3e13_turn lin3e212_merge lin3e486_front lin3e494_range lin3e492_prices.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition each ka i t := List.map (fun j=>Z.to_N (tokJ ka i j)) (seq 2 t).
Definition stripe ka i t := rev (Z.to_N (amount ka i)::each ka i t).
Fixpoint trail (xs:list N) G r :=
 match xs with
 | []=>[S0]^^(N.to_nat G) *> r
 | x::ys=>[S0]^^(N.to_nat (x-2)) *> mk6 *> trail ys G r
 end.
Lemma extend_list ka i t :
 each ka i (S t)=each ka i t++[Z.to_N (tokJ ka i (2+t))].
Proof. unfold each. rewrite seq_S,map_app. reflexivity. Qed.
Lemma extend_stripe ka i t :
 stripe ka i (S t)=Z.to_N (tokJ ka i (2+t))::stripe ka i t.
Proof.
 unfold stripe. rewrite extend_list. cbn [rev]. rewrite rev_app_distr. reflexivity.
Qed.
Lemma trail_join xs x G r :
 trail (xs++[x]) G r=trail xs (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r).
Proof. induction xs as [|a xs IH];[reflexivity|]. cbn [app trail]. rewrite IH. reflexivity. Qed.
Lemma trail_strip xs G r :
 trailR (List.map (fun X=>(X-2)%N) xs) (mk6 *> [S0]^^(N.to_nat G) *> r)=
 mk6 *> trail xs G r.
Proof. induction xs as [|a xs IH];[reflexivity|]. cbn [List.map trailR trail]. rewrite IH. reflexivity. Qed.
Lemma old_token ka i j : 6<=ka -> 2<=j -> 2*j+5<=i<=12*ka ->
 let x:=Z.to_N (tokJ ka i j) in (4098<=x)%N /\ Z.of_N x=tokJ ka i j.
Proof.
 intros K J I x. pose proof (proj1 (linear_price ka i j K J ltac:(lia)
   ltac:(unfold expZ;lia))).
 pose proof (capK_big ka ltac:(lia)). unfold x. lia.
Qed.
Theorem stripe_wipe ka i t l G r : 6<=ka -> 2*(2+t)+5<=i+2<=12*ka ->
 walkS (two_in ka i l) (stripe ka i t) (G+2) r -[tm]->+
 before_child ka (i+2) l (trail (each ka i t) G r).
Proof.
 intros K [I J]. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 apply (proj2 (strip_start ka i K J) l _ (btoks (rev (X::xs))) (repeat Tp (S (N.to_nat G))) r
   (btoks_ge2 _ (Forall_rev D)) eq_refl).
 pose proof (e13_trail [] X xs (repeat Tp (S (N.to_nat G))) r (Forall_nil _) eq_refl D) as L.
 change (lin3w_episodes.fw [] ?w) with w in L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite rs_tl0_rep in L.
 change ([S1]^^6) with mk6 in L. rewrite trail_strip in L. exact L.
Qed.
End lin3e494_front.

Module lin3e494_follow.
Import Individual62 lin3r_rules lin3r_round lin3e35_kap lin3b1_jump lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_inv lin3e484_both
 lin3e484_pre lin3e9_unit lin3e20_asc lin3s3_ret lin3e493_land lin3e493_tail lin3e494_front.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma next_gap ka i j : 6<=ka -> 2<=j -> 2*(S j)+5<=i+2<=12*ka ->
 (remT ka (i+2) (S j)=tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))%Z.
Proof.
 intros K J I.
 pose proof (proj1 (early_data ka (i+2) j K J ltac:(lia))) as E.
 pose proof (proj1 (early_data ka (i+2) (S j) K ltac:(lia) ltac:(lia))) as F.
 pose proof (trail_law ka (i+2) _ 1 j _ J ltac:(lia) E) as T.
 replace (i+2-2) with i in T by lia.
 apply (f_equal (fun l=>nth 1 l 0%Z)) in T.
 change (KR (PK ka)+6-3*(tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))=tokJ ka (i+2) (S j))%Z in T.
 lia.
Qed.
Theorem follow ka i t l G r :
 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> 2+t<=9 -> (4096<=G)%N ->
 let a:=i+2 in let P:=PK ka in let z:=remT ka a (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 before_child ka a l (trail (each ka i t) G r) -[tm]->*
 Arr l (stripe ka a t) P s n (G-4) r.
Proof.
 revert G r. induction t as [|t IH];intros G r K I J H a P z s n;
 assert (HP:1<=P) by (unfold P,PK;lia).
 - change (2+0) with 2 in (value of z).
   destruct (early_data ka a 2 K ltac:(lia) ltac:(unfold a;lia)) as (T & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (early_land ka a 2 K ltac:(lia) (supported 2 ltac:(lia)) ltac:(unfold a;lia)) as D.
   fold z P in D.
   destruct (e9_child P HP _ D) as (B & _ & U & V & Run).
   rewrite Z2N.id in U,V by exact Z. rewrite <-(KR_KU _ HP) in U. fold s n in B,U,V,Run.
   split;[exact Z|]. split;[exact B|]. split;[lia|]. split;[exact V|].
   specialize (Run (ls l [2;Z.to_nat (amount ka a)]) G r H).
   replace (N.to_nat (Z.to_N z)) with (Z.to_nat z) in Run by lia.
   change (stripe ka a 0) with [Z.to_N (amount ka a)]. unfold Arr.
   change (btoks [Z.to_N (amount ka a)]) with [2;N.to_nat (Z.to_N (amount ka a))].
   replace (N.to_nat (Z.to_N (amount ka a))) with (Z.to_nat (amount ka a)) by lia.
   exact Run.
 - set (j:=2+t). set (x:=Z.to_N (tokJ ka i j)).
   destruct (old_token ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as [A X]. fold x in A,X.
   destruct (IH (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r) K ltac:(lia) ltac:(lia) ltac:(lia))
     as (R & B & E & V & Run).
   fold a P j in R,B,E,V,Run.
   set (b:=exS P (Z.to_N (remT ka a j))) in *.
   set (c:=exN P (Z.to_N (remT ka a j))) in *.
   change (2+S t) with (S j) in (value of z).
   destruct (early_data ka a (S j) K ltac:(lia) ltac:(unfold a,j;lia)) as (_ & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (early_land ka a (S j) K ltac:(clear - A j x;lia) (supported (S j) ltac:(unfold j;(clear - J;lia))) ltac:(unfold a,j;(clear - I;lia))) as D.
   fold z P in D.
   pose proof (next_gap ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as Y. fold a P z in Y.
   assert (F:(x-2-4-bOf (S P) b)%N=Z.to_N z) by (clear - A P V Y a b j x z;lia).
   rewrite <-F in D.
   destruct (e9_unit P HP b c (x-2-4)%N G (ls l (btoks (stripe ka a t))) r B ltac:(lia) D H)
    as (S1 & _ & U & Q & Path).
   rewrite F in S1,U,Q,Path. rewrite Z2N.id in U,Q by exact Z.
   fold s n in S1,U,Q,Path. rewrite <-(KR_KU _ HP) in U.
   split;[exact Z|]. split;[exact S1|]. split;[(clear - A F P U V Y a b j n s x z;lia)|]. split;[exact Q|].
   rewrite extend_list,trail_join. eapply evstep_trans;[exact Run|].
   rewrite extend_stripe. unfold Arr. fold j.
   pose proof (proj1 (early_data ka a j K ltac:(unfold j;(clear;lia)) ltac:(unfold a,j;(clear - I;lia)))) as T. fold P in T.
   change (btoks (Z.to_N (tokJ ka a j)::stripe ka a t)) with
    ([2;N.to_nat (Z.to_N (tokJ ka a j))]++btoks (stripe ka a t)).
   rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka a j))) with (6+3*N.to_nat b+N.to_nat c) by lia.
   exact Path.
Qed.
End lin3e494_follow.

Module lin3e494_place.
Import Individual62 lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e17_val lin3e89_climb lin3e83_law lin3e92_inv lin3e9_inv lin3e9_unit
 lin3e212_merge lin3s3_ret lin3e486_front lin3e493_land lin3e494_front lin3e494_follow lin3e221_place lin3e12_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition placed ka i t l w r :=
 walkS l (stripe ka i t) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Definition returned ka i t l m r :=
 walkS l (stripe ka i t) (N.of_nat (5+m)) r.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem early_placement ka a t m l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 -> sufficient ka m ->
 let i:=a+2 in let w:=gapAfter ka i t m in
 4100<=w /\ (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z /\
 returned ka a t (two_in ka a l) m r -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H J B M i w. assert (K:3<=ka) by lia.
 set (G:=N.of_nat (m+3)).
 pose proof (stripe_wipe ka a t l G r H J) as Run.
 destruct (follow ka a t l G r H J B ltac:(unfold G,sufficient in *;lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P. unfold G in P,Run.
 destruct (can_place ka i t m M Y) as (W & V). fold w in W,V.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 assert (Pl:placeB p s (N.of_nat (m+3)-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. unfold expense,fixedCost in V.
   fold p z in V. fold p. unfold sufficient in M. clear - D V M. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as R.
 rewrite dts_train in R by (unfold p,PK;(clear;lia)).
 assert (L:Z.of_N (6+3*s+k)=tokJ ka i (2+t)).
 { pose proof (proj1 (early_data ka i (2+t) H ltac:(clear;lia) ltac:(unfold i;(clear - J;lia)))) as T.
   fold z p in T. clear - U T. lia. }
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by lia.
 split;[exact W|]. split;[exact V|].
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe.
 unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - L;lia). exact R.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e494_place.

Module lin3e493_merge.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair
 lin3e115_entry lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e27_merge lin3e35_size lin3e28_free lin3e212_cost lin3e20_asc lin3e9_unit lin3e9_inv
 lin3e220_merge lin3e493_head lin3e493_window lin3e493_land lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem early_merge ka i j l Xs w r s n :
 (6<=ka)%nat -> (2<=j)%nat -> small_test j=true -> (2*j+5<=i<=12*ka)%nat ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros B J F Inx W. assert (K:(3<=ka)%nat) by (clear - B; lia).
 destruct (early_data ka i j B J Inx) as (_ & _ & _ & A).
 destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 2:{ exact (regular_merge ka i j l Xs w r s n K J (enough_exponent ka i j J ltac:(lia)) A W). }
 destruct (low_windows ka i j J F (proj1 Inx) D) as (off & _ & _ & Win).
 intros P t T Hs U Hb.
 unfold bandR in A. apply Z.leb_le in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=4^Z.of_nat P)
   by (rewrite ED;(clear - A P T t; lia)).
 destruct (mergeB_trail true P (ka+4) (ka+off) s n (KR P) t (remT ka i j mod mZ (ka+off)) Hs Hb U S1 (band6 _ _ S3)
    eq_refl ltac:(rewrite ED;exact Win))
   as (q & rho & m & EM & EP & OG & PE).
 cbv zeta in EP,PE. replace (2*S P+2)%nat with (PEof P) in EP by (unfold PEof;(clear - P; lia)). subst q.
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r
    EM ltac:((clear - W; lia))) as (_ & I & Run).
 exists rho,m. split.
 - unfold paidM,billM,sizeM,gainM. fold P t. split;[exact I|]. split.
   + unfold demand,lin3e212_merge.debit.
     rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
     rewrite N.sub_diag,PE. reflexivity.
   + split;[exact OG|]. rewrite p4_eq. split.
     * exact (merge_floor P (szPL ka 0 K) t T).
     * pose proof (PZ ka K). pose proof (lZ ka K).
       apply (ceiling P (szPL ka 0 K) t);[unfold P,PK;(clear - H H0 P; lia)|(clear - A P t; lia)].
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by lia. exact Run.
Qed.
End lin3e493_merge.

Module lin3e494_step.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry
 lin3e216_room lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e35_size lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e221_place
 lin3e493_land lin3e493_merge lin3e493_tail lin3e494_front lin3e494_follow lin3e486_front lin3e221_full lin3e494_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem stripe_merge ka a t w l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 -> 4100<=w ->
 let i:=a+2 in let j:=2+t in
 exists rho m, paidM ka i j rho m /\
 placed ka a t (two_in ka a l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m.
Proof.
 intros H I J W i j.
 pose proof (hl_K ka ltac:(clear - H;lia)) as L.
 set (G:=(6*LpN (PK ka))%N).
 set (R:=trainS (PK ka) (N.of_nat w) r).
 pose proof (stripe_wipe ka a t l G R H I) as Q.
 destruct (follow ka a t l G R H I J ltac:(unfold G;clear - L;lia))
    as (Y & S1 & U & D & P).
 unfold G in Q,P.
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in Q by (rewrite LpN_eq;lia).
 fold i j in Y,S1,U,D,P.
 destruct (early_merge ka i j l (stripe ka i t) w r _ _ H ltac:(unfold j;(clear;lia))
   (supported j ltac:(unfold j;(clear - J;lia))) ltac:(unfold i,j;(clear - I;lia)) W Y S1 U D) as (rho & m & M & Run).
 exists rho,m. split;[exact M|].
 exact (progress_trans _ _ _ _ Q (evstep_progress_trans _ _ _ _ P Run)).
Qed.
Lemma ample_band ka i t w z :
 3<=ka -> bandR ka i (2+t)=true -> S (sizeM ka)<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K H Q W. unfold bandR in H. apply Z.leb_le in H.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t))
   ltac:(unfold PK;lia) ltac:(lia)) as M.
 change (2*billM ka i (2+t)<3*4^Z.of_nat (sizeM ka))%Z in M.
 rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 assert (N:5<=sizeM ka) by (unfold sizeM,PEof,PK;lia). pose proof (lin3e38_lvk.p4_lin _ N) as U.
 rewrite <-p4_eq in U. pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
Theorem stripe_return ka a t w l r z :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 S (sizeM ka)<=z -> (2*p4 z<=Z.of_nat w)%Z ->
 let i:=a+2 in let j:=2+t in
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\ sufficient ka (countM ka i j) /\
 placed ka a t (two_in ka a l) w r -[tm]->+
 returned ka i t l (countM ka i j) (frozenM ka i t w r).
Proof.
 intros H I J Z W i j. assert (K:3<=ka) by lia.
 pose proof (compare_p4 6 z ltac:(unfold sizeM,PEof,PK in Z;(clear - Z;lia))) as A.
 change (4096<=p4 z)%Z in A.
 destruct (early_data ka i j H ltac:(unfold j;lia) ltac:(unfold i,j;lia)) as (_ & [Y _] & _ & F).
 destruct (ample_band ka i t w z K F Z W) as (O & B).
 destruct (stripe_merge ka a t w l r H I J ltac:(lia)) as (rho & m & M & Run).
 fold i j in M,Run.
 destruct (choose_merge ka i j rho m w l (stripe ka i t) 0 r M ltac:(lia)) as (Q & _ & _ & _ & T).
 destruct (T O) as (_ & X). split;[exact B|]. split;[apply carry_funds;(first [clear - K Y i j; lia | clear - K; lia | clear - Y i j; lia | lia])|].
 exact (progress_trans _ _ _ _ Run (evstep_progress_trans _ _ _ _ Q X)).
Qed.
End lin3e494_step.

Module lin3e494_cycle.
Import lin3e35_cst lin3r_rules lin3e213_pair lin3e92_inv lin3e220_merge lin3e220_choice lin3e221_place lin3e493_land lin3e494_front lin3e486_front
 lin3e221_full lin3e494_place lin3e494_step lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e38_cyc lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma placed_gap ka i t :
 6<=ka -> 2*(2+S t)+5<=i+2 -> i+4<=12*ka ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof.
 intros H I J. assert (K:3<=ka) by lia.
 destruct (early_data ka (i+2) (S (2+t)) H ltac:(lia) ltac:(lia)) as (_ & [A _] & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (early_data ka (i+4) (2+S t) H ltac:(lia) ltac:(lia)) as (_ & [B _] & _).
 destruct (can_place ka (i+4) (S t) _ F ltac:(lia)) as (_ & E).
 unfold produced,cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 replace (2+S t) with (S (2+t)) in E by lia.
 unfold gainM in F,E |- *. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem early_cycle ka i t W l r z :
 6<=ka -> 2*(2+S t)+5<=i+2 -> i+6<=12*ka -> 2+S (S t)<=9 ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 let L:=two_in ka i (two_in ka (i+2) (two_in ka (i+4) l)) in
 (4100<=w /\ Z.of_nat w=cycleGap ka i (2+t)) /\
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (i+6) (S (S (2+t))) rho m /\
 placed ka i (S t) L W r -[tm]->+
 mergedM ka l (stripe ka (i+6) (S (S t))) w (olderGap ka g r) rho m.
Proof.
 intros H I J B U V g w L.
 destruct (stripe_return ka i (S t) W (two_in ka (i+2) (two_in ka (i+4) l)) r z
   H ltac:(lia) ltac:(lia) ltac:(lia) V) as (G & F & P).
 replace (2+S t) with (S (2+t)) in F,P,G by lia.
 destruct (pay_bound ka z g ltac:(lia) U G) as (D & R).
 destruct (early_placement ka (i+2) (S t) _ (two_in ka (i+4) l) (frozenM ka (i+2) (S t) W r) H
   ltac:(lia) ltac:(lia) F) as (A & _ & Q).
 replace (i+2+2) with (i+4) in A,Q by lia. fold w in A,Q.
 destruct (stripe_merge ka (i+4) (S (S t)) w l (olderGap ka g r) H
   ltac:(clear - I J;lia) B A) as (rho & m & M & X).
 replace (i+4+2) with (i+6) in M,X by lia.
 replace (2+S (S t)) with (S (S (2+t))) in M by (clear;lia).
 split;[exact (conj A (placed_gap ka i t H I ltac:(lia)))|].
 split;[exact (conj D R)|]. exists rho,m. split;[exact M|].
 eapply progress_trans;[exact P|]. eapply progress_trans;[exact Q|exact X].
Qed.
End lin3e494_cycle.

Module lin3e497_norm.
Import lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e33_lean lin3e35_hcr lin3e222_guard lin3e222_child lin3e222_values lin3e222_pair
 lin3e32_scal lin3e224_balance lin3e494_cycle.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma three_direct ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof.
 intros K H j x.
 assert (E:expOK i j) by (unfold j,expOK,valOKh in *;lia).
 assert (A:remT ka (i+2) (S j)=fullR ka x).
 { unfold fullR,x. rewrite <- reOf_val. symmetry. apply (remT_re ka K);[unfold j;lia|exact E]. }
 assert (B:remT ka (i+4) (S j)=placeR ka x).
 { replace (i+4)%nat with (i+2+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold j,expOK in *;lia).
   rewrite A. unfold placeR. reflexivity. }
 split;[exact A|]. split;[exact B|].
 replace (i+6)%nat with (i+4+2)%nat by lia.
 rewrite <- (remT_re ka K) by (unfold j,expOK in *;lia).
 rewrite B,reOf_val. unfold childR. reflexivity.
Qed.
Lemma normalized_direct ka i t :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w.
 destruct (three_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)) as (B & C & D).
 pose proof (placed_gap ka i t K ltac:(lia) ltac:(lia)) as W. unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W.
 unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
Lemma shift_direct ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K V.
 replace (2+t)%nat with (S t+1)%nat by lia.
 replace (2+S (S t))%nat with (S t+3)%nat by lia.
 symmetry. apply (T4_C ka K);[lia|unfold valOKh,expOK in *;lia].
Qed.
End lin3e497_norm.

Module lin3e496_fund.
Import lin3e35_cst lin3r13_psi lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e214_end lin3e216_room lin3e83_law lin3e37_lean lin3e16_child
 lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e223_place lin3e223_token lin3e493_land lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem upper_from_bound ka i j w s m :
 (3<=ka)%nat -> 2*childTest ka i j w<=m5K ka -> childNumbers ka i j w s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m) /\
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof.
 intros K B (S1 & E & M).
 split.
 - rewrite (proj1 (sizes_upper ka)),p4plus.
   rewrite <- (proj2 (width_eq ka)),<-p4_eq in B.
   unfold childTest in B. rewrite <- (proj2 (width_eq ka)) in B.
   change (2*(psiIn ka i j-(Z.of_nat w-4)+(4*Z.of_nat (sizeM ka)+8))<=5*p4 (sizeM ka)) in B.
   assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
   pose proof (square_lower _ _ _ Q (width_large ka K) B) as T.
   unfold childPsi15,CD in E. fold (childWidth ka) in E.
   unfold FF in E. rewrite (proj2 (sizes_upper ka)),<-p4_eq,fourS in E.
   replace (Z.of_nat (childWidth ka)) with (Z.of_nat (sizeM ka)-1) in E
      by (pose proof (proj1 (width_eq ka));lia).
   unfold psi in E. unfold bigToken. clear - E T. lia.
 - unfold psi in E. unfold bigToken. clear - E M. lia.
Qed.
Theorem lower_from_range ka i t X :
 (6<=ka)%nat -> (2*(2+t)+5<=i<=12*ka)%nat -> 3*p4 (upperP ka)<=Z.of_N X ->
 let w:=lowerGap ka i t X in
 (4098<=X)%N /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros H I Y w. assert (K:(3<=ka)%nat) by lia.
 destruct (early_data ka i (2+t) H ltac:(lia) I) as (D & [T _] & _).
 rewrite (KR_K ka K) in D.
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. lia.
Qed.
End lin3e496_fund.

Module lin3e497_balance.
Import lin3e35_cst lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e16_turn lin3e223_place
 lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_rear lin3e492_prices lin3e492_band lin3e494_step
 lin3e494_cycle lin3e496_fund lin3e497_norm lin3e134_tok lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma direct_rear ka i t X : (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K0 H U g. assert (K:(3<=ka)%nat) by lia.
 destruct (three_direct ka i t K ltac:(unfold expOK;lia)) as (B & _).
 pose proof (proj2 (linear_price ka (i+2) (2+S t) K0 ltac:(lia) ltac:(lia)
    ltac:(unfold expZ;lia))) as M.
 assert (Q:(S (sizeM ka)<=upperP ka)%nat).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (lower_from_range ka i t X K0 ltac:(lia) U) as (_ & L & _).
 destruct (ample_band _ _ _ _ _ K M Q L) as (O & Y).
 destruct (gap_child ka (upperP ka) g K Q Y) as (_ & Z0 & _). rewrite Z0.
 set (W:=lowerGap ka i t X) in *.
 assert (W0:Z.of_nat W=Z.of_N X-2-4-KKv ka+4*remT ka i (2+t)-UKKv ka).
 { rewrite (KR_K ka K),(UK_K ka K). pose proof (compare_p4 1 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as H0.
   change (4<=p4 (upperP ka)) in H0. unfold W,lowerGap in L |- *. clear - L H0. lia. }
 unfold overOK in O. change (signedM ka (i+2) (S (2+t)) W+Z.of_nat (cOv (sizeM ka))<=0) in O.
 assert (V:Z.of_nat g= -signedM ka (i+2) (S (2+t)) W-Z.of_nat (cOv (sizeM ka))).
 { unfold g,cycleRear,residueM,remain. clear - O. lia. }
 rewrite V. unfold signedM,billM,lin3e212_merge.debit. rewrite W0,B.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)).
 unfold outputGap. rewrite (cOvK_4 ka K),(cOvPE_K ka K). lia.
Qed.
Lemma direct_data ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K0 H C x X. assert (K:(3<=ka)%nat) by lia.
 destruct (normalized_direct _ _ _ K0 H) as (P & M).
 pose proof (placed_gap ka i t K0 ltac:(lia) ltac:(lia)) as W.
 destruct (cycle_bounds ka i (2+t) _ K0 ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia) W) as (_ & O).
 destruct (upper_from_bound _ _ _ _ _ _ K O C) as (L & V).
 rewrite P,M in V. split;[exact L|]. split;[exact V|].
 destruct C as (U & T & _). unfold x. rewrite (bOf_psi _ _ U),<-P,<-T.
 unfold above,childWidth. lia.
Qed.
Theorem direct_balance ka i t j d s m u v :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> (2*(2+d)+5<=j /\ j+6<=12*ka)%nat ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B.
 destruct (direct_data _ _ _ _ _ K H A) as (L & X & _).
 destruct (direct_data _ _ _ _ _ K J B) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ ltac:(lia) X) as R.
 unfold newGap,upperReturn. rewrite (direct_rear _ _ _ _ K J L).
 clear - U R. lia.
Qed.
End lin3e497_balance.
