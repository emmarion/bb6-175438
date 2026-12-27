(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c0_to_c0_closure c1_to_z09_cross d0_to_e12_ret d31_to_e16_pi e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e38_to_e579_speed e39_to_e523_paid e40_to_e108_tow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e229_last.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma last_index (rs:list Z) : forall a, nth (length rs) (a::rs) 0=last (a::rs) 0.
Proof. induction rs; intro a0; [reflexivity|exact (IHrs a)]. Qed.
Lemma geo_last lam kap r rs :
 GeoL lam kap (r::rs) ->
 lam ^ Z.of_nat (length rs) * vL lam kap (last (r::rs) 0)
 = muL lam ^ Z.of_nat (length rs) * vL lam kap r.
Proof.
 intro H. rewrite <-last_index. apply geoL_nth; [exact H|lia].
Qed.
Lemma last_rises lam kap r s rs ss :
 2<=lam -> s=lam*r+kap -> 0<=vL lam kap r ->
 GeoL lam kap (r::rs) -> GeoL lam kap (s::ss) ->
 (length ss=length rs \/ length ss=S (length rs)) ->
 last (r::rs) 0 <= last (s::ss) 0.
Proof.
 intros L A V H T E. apply (vL_mono lam L kap).
 pose proof (geo_last _ _ _ _ H) as B. pose proof (geo_last _ _ _ _ T) as C.
 apply (vL_aff lam L) in A. rewrite A in C.
 assert (U:2<=muL lam) by (unfold muL;lia).
 apply (Z.mul_le_mono_pos_l _ _ (lam^Z.of_nat (length ss)) ltac:(apply Z.pow_pos_nonneg;lia)).
 rewrite C. destruct E as [E|E];rewrite E.
 - rewrite B. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|nia].
 - rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   rewrite <-Z.mul_assoc,B.
   replace (muL lam * muL lam ^ Z.of_nat (length rs) * (lam * vL lam kap r))
    with (lam * (muL lam ^ Z.of_nat (length rs) * (muL lam * vL lam kap r))) by ring.
   apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|nia].
Qed.
End lin3e229_last.

Module lin3e229_facts.
Import lin3e9_unit lin3e9_inv lin3e223_place lin3e38_fin lin3e34_tr lin3e38_k2 lin3e227_upper lin3e27_geo lin3e38_up lin3e229_last.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition highLast ka d st := last (newLv (KR (upperP ka)) d (rsOf st)) 0.
Definition fits ka d st := capSb lam2 (kap2K ka) (M2K ka) d (rsOf st)=true.
Definition boundedU ka x :=
 x mod mZ (ka+5)=c2K ka /\ 0<=x /\ 4*x<=4^Z.of_nat (upperP ka).
Lemma high_last ka d st : (3<=ka)%nat -> UpPre ka d st -> fits ka d st ->
 boundedU ka (highLast ka d st) /\ 0<=vL lam2 (kap2K ka) d /\
 exists tl, length tl=length (rsOf st) /\ GeoL lam2 (kap2K ka) (d::tl) /\
 highLast ka d st=last (d::tl) 0.
Proof.
 intros K [[T G] F] H.
 pose proof (lvk2_K ka K) as A. fold (upperP ka) in A.
 pose proof (lin3e40_lvg.crossG_core lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ (lin3e40_lvg.LvK_LvG _ _ _ _ _ _ _ _ _ _ A) (rsOf st) d 4096%N T F
   (capSb_ok _ _ _ _ _ H) (N.le_refl _)) as B.
 cbv zeta in B. rewrite <- (newLv_eq _ _ eq_refl) in B.
 destruct B as (_ & (_ & _ & R & V) & L & _ & _ & C & X & _ & _ & tl & E).
 unfold highLast. split.
 - unfold boundedU. split;[exact C|].
   destruct A as (_ & _ & _ & L0 & _).
   unfold M2K in X. fold (upperP ka) in X.
   clear - X L0. lia.
 - rewrite E in V,R,L |- *. split;[exact (Forall_inv V)|].
   exists tl. cbn [length] in L. exact (conj (Nat.succ_inj _ _ L) (conj R eq_refl)).
Qed.
Lemma risingU ka d e st st' : (3<=ka)%nat ->
 UpPre ka d st -> fits ka d st -> UpPre ka e st' -> fits ka e st' ->
 e=lam2*d+kap2K ka ->
 (length (rsOf st')=length (rsOf st) \/ length (rsOf st')=S (length (rsOf st))) ->
 highLast ka d st<=highLast ka e st'.
Proof.
 intros K P F Q B E L.
 destruct (high_last _ _ _ K P F) as (_ & V & rs & J & R & X).
 destruct (high_last _ _ _ K Q B) as (_ & _ & ss & M & T & Y).
 rewrite X,Y. eapply last_rises;[|exact E|exact V|exact R|exact T|rewrite J,M;exact L].
 exact (proj1 (proj2 (lvk2_K ka K))).
Qed.
End lin3e229_facts.

Module lin3e230_cross.
Import lin3e17_val lin3t_round lin3b1_jump lin3r13_psi lin3e27_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e223_place lin3e224_cross lin3e38_fin
 lin3e34_tr lin3e38_k2 lin3e227_upper lin3e8_arith lin3e38_up lin3e11_inv lin3e229_facts lin3e32_lv2 lin3e17_valb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition labelsU ka d rs s n Bs :=
 let K:=KR (upperP ka) in
 map Z.of_N (rev Bs)=Z.of_N (bigToken s n)::
 map (fun x=>K+6-3*x) (removelast (newLv K d rs)).
Definition heightU ka x := 128*4^Z.of_nat (upperP ka)*x+PEc (S (upperP ka)) (KR (upperP ka)) true.
Theorem cross_trail ka d rs g gf s n G :
 let st:lst:=(rs,bigSix ka,Some g,Some gf) in let P:=upperP ka in
 let x:=highLast ka d st in let L:=bigSix ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 UpPre ka d st -> fits ka d st ->
 exists Bs s1 n1 rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 labelsU ka d rs s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE (qHigh ka) tE) rho=heightU ka x.
Proof.
 intros st P x L K T E [[V _] F] A.
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 pose proof H as U.
 destruct H as (HP & _ & _ & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (lin3e40_lvg.crossG_core lin3e15_inst.ucfz _ _ _ _ _ _ _ _ _ _ (lin3e40_lvg.LvK_LvG _ _ _ _ _ _ _ _ _ _ U) rs d L V F (capSb_ok _ _ _ _ _ A) J)
   as (C & _ & _ & R & X & M & Z0 & _).
 rewrite <- (newLv_eq _ _ eq_refl) in X,M,Z0,R.
 change (rAt (KR P) d (map gz (gapsOf P rs))=x) in X.
 assert (Band:0<=D02K ka+4*last (newLv (KR P) d rs) 0<=4^Z.of_nat P)
   by (clear - LO D0 DM Z0;lia).
 rewrite <-E in C.
 pose proof (lin3e40_cross.mergeU_core lin3e15_inst.ucfz (proj1 lin3e40_lvg.ClsOb_cfz) (proj1 (proj2 lin3e40_lvg.ClsOb_cfz)) (proj2 (proj2 lin3e40_lvg.ClsOb_cfz)) P HP false (ka+5) (ka+5) (c2K ka) (KR P) (D02K ka)
   eq_refl D W B (gapsOf P rs) s n G T C) as Q.
 cbv zeta in Q. rewrite E,X,R in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & T1 & T2 & O & Y & Z1).
 exists Bs,a,b,rho,m. exact (conj T1 (conj T2 (conj Z1 (conj O Y)))).
Qed.
End lin3e230_cross.

Module lin3e238_capacity.
Import lin3e27_geo lin3e229_last.
Local Open Scope Z_scope.
Lemma shift_capacity l k h tl C j :
 2<=l -> GeoL l k (h::tl) ->
 capL l C (vL l k h) (j+length tl) ->
 capL l C (vL l k (last (h::tl) 0)) j.
Proof.
 intros L T H. unfold capL in *.
 rewrite Nat2Z.inj_add,!Z.pow_add_r in H by lia.
 pose proof (geo_last _ _ _ _ T) as E.
 rewrite <-Z.mul_assoc,<-E in H.
 apply (Z.mul_le_mono_pos_l _ _ (l^Z.of_nat (length tl)) ltac:(apply Z.pow_pos_nonneg;lia)).
 rewrite Z.mul_comm with (n:=l^Z.of_nat j) in H. rewrite Z.mul_assoc in H. rewrite (Z.mul_comm (muL l^Z.of_nat j)) in H.
 rewrite !Z.mul_assoc. exact H.
Qed.
Lemma cap_three l C V j :
 3<=l -> 0<=V -> capL l C V j -> 3^Z.of_nat j*V<=C.
Proof.
 intros L A H. unfold capL in H.
 apply (Z.mul_le_mono_pos_l _ _ (l^Z.of_nat j) ltac:(apply Z.pow_pos_nonneg;lia)).
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia. eapply Z.le_trans;[|exact H].
 apply Z.mul_le_mono_nonneg_r;[exact A|]. apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma room_tiny l a u k M :
 l=lam2 -> 0<=u -> 1<=k -> M<=a ->
 3^240*vL l k u<=vL l k M ->
 2^300*vL l k u<=a.
Proof. intros ->. unfold vL,lam2. lia. Qed.
End lin3e238_capacity.

Module lin3e257_exit.
Import lin3e9_unit lin3e41_tow lin3e229_last lin3e27_geo lin3e8_arith lin3e38_up.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exitR l k r n :=
 ((muL l ^ Z.of_nat n * vL l k r / l ^ Z.of_nat n)-k)/(l-1).
Lemma exact_quotient a b c : b<>0 -> b*c=a -> a/b=c.
Proof. intros H <-. rewrite Z.mul_comm,Z.div_mul by assumption. reflexivity. Qed.
Lemma exit_value l k r xs :
 2<=l -> GeoL l k (r::xs) ->
 last (r::xs) 0=exitR l k r (length xs).
Proof.
 intros L H. unfold exitR.
 rewrite <- (geo_last _ _ _ _ H).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;lia).
 symmetry. apply exact_quotient;[lia|unfold vL;ring].
Qed.
Theorem scalar_exit d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 last (newLv (KR (dP d)) r (rsOf s)) 0 =
 exitR (dlam d) (dkap d) r (length (rsOf s)).
Proof.
 intros D (( _ & _ & G & _) & _) (_ & _ & H).
 change (GeoL (dlam d) (dkap d) (rsOf s)) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rsOf s with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct (rsOf s);[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ (KR (dP d)) _ r G B)) as T.
 unfold newLv.
 assert (E:length (trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf s)))=S (length (rsOf s)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf s))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E |- *. injection E as E. rewrite <-E. exact (exit_value _ _ _ _ L T).
Qed.
End lin3e257_exit.

Module lin3e524_update.
Import lin3e27_geo lin3e39_link lin3e257_exit lin3e523_paid.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma exit_mass l k r q j :
 2<=l -> (j<=q)%nat ->
 let r1:=Nat.iter q (scG l k) r in
 vL l k (exitR l k r1 j)=muL l^Z.of_nat j*vL l k (Nat.iter (q-j) (scG l k) r).
Proof.
 intros L J r1.
 assert (V:vL l k r1=l^Z.of_nat j*vL l k (Nat.iter (q-j) (scG l k) r)).
 { unfold r1. rewrite !scaled_mass,Z.mul_assoc,<-Z.pow_add_r by lia. f_equal. f_equal. lia. }
 unfold exitR. rewrite V.
 rewrite Z.mul_comm,<-Z.mul_assoc,(Z.mul_comm (l^Z.of_nat j)),Z.div_mul
   by (apply Z.pow_nonzero;lia).
 set (x:=Nat.iter (q-j) (scG l k) r).
 assert (A:forall i, vL l k (Nat.iter i (reG l k) x)=muL l^Z.of_nat i*vL l k x).
 { intro i. induction i as [|i IH].
   - change (muL l^Z.of_nat 0) with 1. rewrite Z.mul_1_l. reflexivity.
   - change (Nat.iter (S i) (reG l k) x) with (reG l k (Nat.iter i (reG l k) x)).
     rewrite vL_reG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite (Z.mul_comm (vL l k x)),<-A.
 unfold vL. rewrite Z.add_simpl_r,(Z.mul_comm (l-1) (Nat.iter _ _ _)),Z.div_mul by lia. ring.
Qed.
End lin3e524_update.

Module lin3e530_ledger.
Import lin3e34_tr lin3e9_unit lin3e257_exit lin3e39_link lin3e523_paid lin3e524_update lin3e27_geo lin3e8_arith.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_inv.btoks lin3r13_psi.psi.
Section Scan.
Variables l k r:Z.
Hypothesis L:2<=l.
Definition inputAt Q := Nat.iter Q (scG l k) r.
Definition passAt Q j := exitR l k (inputAt Q) j.
Definition tagged Q := passAt (Q-1).
Definition ledger Q m := map (tagged Q) (seq 0 m).
Lemma first_tagged Q : tagged (S Q) 0=inputAt Q.
Proof.
 unfold tagged,passAt. replace (S Q-1)%nat with Q by lia.
 unfold exitR. change (muL l^Z.of_nat 0) with 1. change (l^Z.of_nat 0) with 1.
 rewrite Z.mul_1_l,Z.div_1_r. apply exact_quotient;[lia|]. unfold vL. ring.
Qed.
Lemma advance_tagged Q j : (j<Q)%nat ->
 tagged (S Q) (S j)=4*tagged (S Q) j-3*tagged Q j.
Proof.
 intro J. unfold tagged,passAt,inputAt. replace (S Q-1)%nat with Q by lia.
 apply (Z.mul_reg_l _ _ (l-1));[lia|].
 assert (A:forall a b, (b<=a)%nat ->
    (l-1)*exitR l k (Nat.iter a (scG l k) r) b=
    muL l^Z.of_nat b*(l^Z.of_nat (a-b)*vL l k r)-k).
 { intros a b B. rewrite <-scaled_mass,<-(exit_mass l k r a b L B). unfold vL. ring. }
 assert (E:forall a b c:Z,a*(b*c)=b*(a*c)) by (intros;ring).
 rewrite Z.mul_sub_distr_l,!(E (l-1) _ (exitR _ _ _ _)).
 rewrite !A by lia.
 replace (Q-S j)%nat with (Q-1-j)%nat by lia.
 replace (Q-j)%nat with (S (Q-1-j)) by lia.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma scan_tags Q t j m :
 (j+m<=Q)%nat ->
 trR t (tagged (S Q) j) (map (gOut t) (map (tagged Q) (seq j m)))=
 map (tagged (S Q)) (seq j (S m)).
Proof.
 revert j. induction m as [|m IH];intros j J;[reflexivity|].
 cbn [seq map trR]. f_equal.
 replace (gOut t (tagged Q j)+4*tagged (S Q) j-t) with (tagged (S Q) (S j))
   by (rewrite advance_tagged by lia;unfold gOut;lia).
 apply (IH (S j));lia.
Qed.
Theorem rewrite_ledger Q m P : (m<=Q)%nat ->
 newL P (inputAt Q) (ledger Q m)=ledger (S Q) (S m).
Proof.
 intro M. pose proof (scan_tags Q (KR P) 0 m M) as T.
 rewrite first_tagged in T. exact T.
Qed.
Theorem drop_ledger Q m P : (m<=Q)%nat ->
 removelast (newL P (inputAt Q) (ledger Q m))=ledger (S Q) m.
Proof.
 intro M. rewrite rewrite_ledger by assumption. unfold ledger.
 rewrite seq_S,map_app. apply removelast_last.
Qed.
Lemma last_ledger Q m P : (m<=Q)%nat ->
 last (newL P (inputAt Q) (ledger Q m)) 0=passAt Q m.
Proof.
 intro M. rewrite rewrite_ledger by exact M. unfold ledger. rewrite seq_S,map_app.
 cbn [map]. rewrite last_last. unfold tagged. replace (S Q-1)%nat with Q by lia. reflexivity.
Qed.
End Scan.
End lin3e530_ledger.

Module lin3e549_four.
Import lin3e27_geo lin3e39_link lin3e524_update lin3e530_ledger.
Local Open Scope Z_scope.
Section Diagonal.
Variables l k r : Z.
Hypothesis L : 2<=l.
Local Notation pay := (passAt l k r).
Lemma same_marker q j : (j<=q)%nat ->
 pay (S q) j=scG l k (pay q j).
Proof.
 intro J. apply (Z.mul_reg_l _ _ (l-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ k)). change (vL l k (pay (S q) j)=vL l k (scG l k (pay q j))).
 rewrite vL_scG. unfold passAt,inputAt.
 rewrite !exit_mass by lia. replace (S q-j)%nat with (S (q-j)) by lia.
 change (Nat.iter (S (q-j)) (scG l k) r) with (scG l k (Nat.iter (q-j) (scG l k) r)).
 rewrite vL_scG. ring.
Qed.
Lemma next_marker q j : (j<=q)%nat ->
 pay (S q) (S j)=reG l k (pay q j).
Proof.
 intro J. apply (Z.mul_reg_l _ _ (l-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ k)). change (vL l k (pay (S q) (S j))=vL l k (reG l k (pay q j))).
 rewrite vL_reG. unfold passAt,inputAt.
 rewrite !exit_mass by lia. replace (S q-S j)%nat with (q-j)%nat by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Theorem cycle_payments q j : (j<=q)%nat ->
 let x:=pay q j in
 pay (S q) (S j)=reG l k x /\
 pay (S (S q)) (S (S j))=rbG l k x /\
 pay (S (S (S q))) (S (S j))=rcG l k x /\
 pay (S (S (S (S q)))) (S (S (S j)))=rdG l k x /\
 pay (S (S (S (S q)))) (S (S j))=T4G l k x.
Proof.
 intros J x. unfold rbG,rdG,T4G,rcG,x.
 rewrite (next_marker (S (S (S q))) (S (S j))) by lia.
 rewrite (same_marker (S (S (S q))) (S (S j))) by lia.
 rewrite (same_marker (S (S q)) (S (S j))) by lia.
 rewrite (next_marker (S q) (S j)),(next_marker q j) by lia.
 unfold reG,scG,muL. repeat split;ring.
Qed.
End Diagonal.
End lin3e549_four.
