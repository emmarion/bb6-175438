(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e12_ret d40_to_r20_jumpc e12_to_e40_clsx e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e227_to_e610_mature
 e232_to_e493_land e26_to_e485_digits e27_to_e28_merge e28_to_e272_landing e30_to_e40_chk e38_to_e579_speed e38_to_e772_index e481_to_e597_fixed
 e482_to_e492_rem e488_link_to_link e495_class_to_class e67_to_e72_word e83_to_e89_tokj e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e495_res.
Import lin3e83_law lin3e92_inv lin3e224_balance lin3e224_class lin3e35_kap lin3e38_k2 lin3e35_hcr lin3e495_class lin3e492_rem lin3e482_bill
 lin3e482_price lin3e18_geo lin3e488_res lin3e481_mod lin3e93_sweep.
Local Open Scope Z_scope.
Lemma slope_low ka w : (2*w<=P0K ka)%nat -> exists z,upperSlope ka=4+p4 w*z.
Proof.
 intro W. destruct (factor4 w (PK ka) ltac:(unfold PK;lia)) as [a A].
 destruct (factor4 w (2*PK ka+3+2) ltac:(unfold PK;lia)) as [b B].
 unfold upperSlope,lin3e16_child.FF. rewrite A,B.
 exists (2*b*(266863875*(128*(p4 w*a))-1046525)-1021*128*a). ring.
Qed.
Lemma const_low ka w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z, 3*CONK ka=828*p4 ka-249+p4 w*z.
Proof.
 intros K W. pose proof (CON_K ka K) as C.
 pose proof (P_u ka K) as P. rewrite <-p4_eq in P.
 destruct (factor4 w (S (PK ka)) ltac:(unfold PK;lia)) as [a A].
 destruct (factor4 w (S (2*PK ka+3)) ltac:(unfold PK;lia)) as [b B].
 destruct (factor4 w (S (2*PK ka+4)) ltac:(unfold PK;lia)) as [c D].
 rewrite A,B,D in C. exists (-48*a-8*b+2*c). lia.
Qed.
Lemma cr_low ka w : (2*w<=P0K ka)%nat ->
 exists z,crK ka=17170*p4 ka-1819+p4 w*z.
Proof.
 intro W. unfold crK,PbK. destruct (factor2 w (Z.of_nat (S (P0K ka))) ltac:(lia)) as [b B].
 rewrite p2_pow in B. rewrite B,<-p4_eq. exists (1020*b). lia.
Qed.
Lemma upper_sum x S C R a b c d M u y :
 15*x=107-1010*u-y+M*a -> S=4+M*b ->
 3*C=828*u-249+M*c -> R=17170*u-1819+M*d ->
 exists z,15*(4+C+267911425*x+1050633*R+S*(267911425*(255*x+R)))=
 -5960*u-115-273537564925*y+M*z.
Proof.
 intros E F G H. rewrite F.
 exists (5*c+273537564925*a+16090444995*d+
         15*b*267911425*(255*x+R)).
 ring_simplify. lia.
Qed.
Lemma upper_low ka i t w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> 0<=shift_exp i t ->
 exists z,15*balanced ka (remT ka i (2+t))=
 -5960*p4 ka-115-273537564925*Yq ka i (2+t)+p4 w*z.
Proof.
 intros K W E.
 destruct (rem_digits ka i (2+t) w K W ltac:(lia)
  ltac:(unfold expOK;unfold shift_exp in E;lia)) as [a A].
 destruct (slope_low ka w W) as [b B].
 destruct (const_low ka w K W) as [c C].
 destruct (cr_low ka w W) as [d D].
 unfold balanced,upperBalance,upperBase. rewrite step_delta. unfold vv.
 exact (upper_sum _ _ _ _ _ _ _ _ _ _ _ A B C D).
Qed.
Definition upper_res ka i t w :=
 (adjust w*(5960*p4 ka+115+273537564925*Yq ka i (2+t))) mod p4 w.
Theorem upper_residue ka i t w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> 0<=shift_exp i t ->
 balanced ka (remT ka i (2+t)) mod p4 w=upper_res ka i t w.
Proof.
 intros K W E. destruct (upper_low _ _ _ _ K W E) as [z Z].
 rewrite (residue15 _ _ _ z Z). unfold upper_res. f_equal. ring.
Qed.
End lin3e495_res.

Module lin3e498_short.
Import lin3s7_blk lin3r20_jumpc lin3e19_can lin3e12_inv2 lin3e495_res lin3e9_inv lin3e12_unit2.
Local Open Scope N_scope.
Definition land_number (P:N) (h:nat) (c : Z) : bool :=
  let Ym := Z.to_N (((-12-3*Z.of_N P) + 4 - (c - c mod 4)) mod mZ h) in
  let om := lowW Ym h in
  Nat.leb 3 h && (N.of_nat h<=?P) && (c mod 4 =? 3)%Z && (Ym mod 4 =? 0)%N &&
  match tail3 om with
  | Some u =>
    match okS (wIn u), okS (wOut u) with
    | Some (_, s1), Some (_, s2) => ((P - N.of_nat h) <=? s1)%N && ((P - N.of_nat h) <=? s2)%N
    | _, _ => false
    end
  | None => false
  end.
Definition merge_number (p:N) (k0 jw : nat) (dm : N) : bool :=
  let M := p4 (S (S jw)) in
  let xm := (M - dm) mod M in
  Nat.leb 2 k0 && Nat.leb k0 jw && (N.of_nat (2*k0+jw+2)<=?p) && (4 * (2*p+1) + 7 <=? p4 k0)
  && (dm mod 4 =? 0) && negb (dm =? 0)
  && (okb (lowW xm (S jw)) && (Tv (lowW xm (S jw)) + 4*(p+1)+7<=?4^N.of_nat (S (S jw))))
  && negb ((xm / p4 jw) mod 4 =? 3) && okb (lowW (4 * xm) (jw + 1)).
Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition high_size ka := 184*((lin3e93_sweep.p4 ka-1)/3)+48.
Definition high_test ka i t h :=
 let P:=high_size ka in let c:=upper_res ka i t (S h) in
 (land_number (Z.to_N P) h c,
 merge_number (Z.to_N P) (ka+5) h (Z.to_N ((12*P+16+4*c) mod (lin3e93_sweep.p4 (S (S h)))))).
End lin3e498_short.

Module lin3e498_range.
Import lin3e498_short.
Local Open Scope nat_scope.
Definition extra ka :=
 if Nat.eqb ka 16 then 9 else
 if Nat.eqb ka 13 || Nat.eqb ka 20 || Nat.eqb ka 24 then 6 else 5.
Lemma extra_limits ka : 5<=extra ka<=9.
Proof. unfold extra. repeat destruct (_ =? _);simpl;lia. Qed.
Definition both_at ka h :=
 let '(a,b):=high_test ka 12 1 h in a && b.
Theorem short_cases ka : 6<=ka<45 ->
 high_test ka 12 1 (ka+extra ka)=(true,true).
Proof.
 intro K.
 assert (A:forallb (fun k=>both_at k (k+extra k)) (seq 6 39)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in A. specialize (A ka ltac:(apply in_seq;lia)).
 unfold both_at in A. destruct (high_test _ _ _ _) as [[] []];cbn in A;congruence.
Qed.
End lin3e498_range.

Module lin3e498_num.
Import lin3b1_jump lin3e35_kap lin3e20_zone lin3e9_unit lin3e9_inv lin3e35_hcr lin3e38_sz lin3e223_place Znumtheory Zpow_facts lin3e38_fin
 lin3e28_merge lin3e495_res lin3e498_short lin3e498_cross lin3e28_crit lin3e12_inv2 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_exact ka : (6<=ka)%nat -> high_size ka=Z.of_nat (upperP ka).
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)).
 unfold high_size,upperP,Pnx,PK,P0K. rewrite p4_eq. lia.
Qed.
Lemma nat_test a b : (N.of_nat a<=?N.of_nat b)%N=Nat.leb a b.
Proof.
 destruct (Nat.leb a b) eqn:E.
 - apply Nat.leb_le in E. apply N.leb_le. lia.
 - apply Nat.leb_gt in E. apply N.leb_gt. lia.
Qed.
Lemma merge_numeric P k h d :
 merge_number (N.of_nat P) k h d=mwin false P k h d.
Proof.
 unfold merge_number,mwin,crB4.
 rewrite nat_test. replace (N.of_nat (2*P+1)) with (2*N.of_nat P+1)%N by lia.
 replace (N.of_nat (S P)) with (N.of_nat P+1)%N by lia. reflexivity.
Qed.
Lemma high_mod P h c : RegSz P -> (S h<=P)%nat ->
 (AP P+4-(c-c mod 4)) mod mZ h=
 (-12-3*Z.of_N (N.of_nat P)+4-(c-c mod 4)) mod mZ h.
Proof.
 intros R H. rewrite (AP_R _ R). pose proof (L_A _ R).
 set (x:=-12-3*Z.of_N (N.of_nat P)+4-(c-c mod 4)).
 replace (6*Z.of_N (LpN P)-3*Z.of_nat P-10+4-(c-c mod 4))
   with (x+8*4^Z.of_nat P) by (unfold x;lia).
 replace (Z.of_nat P) with (Z.of_nat (P-S h)+Z.of_nat (S h)) by lia.
 rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc. unfold mZ. apply Z.mod_add. apply Z.pow_nonzero;lia.
Qed.
Lemma land_numeric P h c : RegSz P -> (S h<=P)%nat ->
 land_number (N.of_nat P) h c=Wok2 P h c.
Proof.
 intros R H. unfold land_number,Wok2.
 rewrite nat_test,(high_mod _ _ _ R H),Nat2N.inj_sub. reflexivity.
Qed.
Theorem high_numeric ka i t h :
 (6<=ka)%nat -> (S h<=upperP ka)%nat ->
 (high_test ka i t h=(true,true) <->
 highWindow ka h (ka+5) (upper_res ka i t (S h))).
Proof.
 intros K H. unfold high_test,highWindow,D02K. fold (upperP ka).
 rewrite high_exact by exact K.
 replace (Z.to_N (Z.of_nat (upperP ka))) with (N.of_nat (upperP ka)) by lia.
 rewrite land_numeric by (try exact H;apply regP2;lia).
 rewrite merge_numeric,p4_eq. split;[intro E;inversion E;auto|intros [A B];rewrite A,B;reflexivity].
Qed.
End lin3e498_num.

Module lin3e498_value.
Import lin3s7_blk lin3e213_train lin3e83_law lin3e223_place Znumtheory Zpow_facts lin3e12_unit2 lin3e495_res lin3e38_win lin3e498_words lin3e69_stop
 lin3e481_width lin3e488_res lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition new_c n := upper_res (n+45) 12 1 (S (n+50)).
Lemma powers_high n :
 p4 (n+45)=1237940039285380274899124224*p4 n /\ p4 (S (n+50))=5070602400912917605986812821504*p4 n /\
 p4 (n+50)=1267650600228229401496703205376*p4 n /\ p4 (S (S (n+50)))=20282409603651670423947251286016*p4 n.
Proof.
 rewrite !fourS,!p4plus. change (p4 45) with 1237940039285380274899124224.
 change (p4 50) with 1267650600228229401496703205376. repeat split;ring.
Qed.
Lemma size_high n :
 3*Z.of_nat (upperP (n+45))=227780967228509970581438857216*p4 n-40.
Proof.
 pose proof (P2_u (n+45) ltac:(lia)) as A.
 rewrite <-p4_eq,(proj1 (powers_high n)) in A. unfold upperP. lia.
Qed.
Lemma high_value n :
 let P:=Z.of_nat (upperP (n+45)) in let T:=Z.of_N (Tv (wNF (uL2 n))) in
 new_c n=p4 (S (n+50))-5-3*P-T.
Proof.
 intros P T. destruct (powers_high n) as (A & B & _).
 pose proof (size_high n) as V. fold P in V.
 pose proof (lin3e498_words.wNF_Tv n) as L.
 pose proof (radix_Z n) as R. pose proof (lin3e19_can.p4_pos n) as F.
 assert (D:3*T=792281625142643375935439503360*p4 n+123475272527927852662700114048)
   by (unfold T;lia).
 set (z:=p4 (S (n+50))-5-3*P-T).
 assert (E:15*z= -5960*p4 (n+45)-115-273537564925*Yq (n+45) 12 3+
             p4 (S (n+50))*51974707253471786041344015).
 { unfold Yq,cqK. change (1021^Z.of_nat (3-2)) with 1021.
   change (p2 (4*Z.of_nat 12-6-8*Z.of_nat (3-2))) with 17179869184.
   change (uK (n+45)) with (4^Z.of_nat (n+45)). rewrite <-p4_eq. unfold z. lia. }
 assert (Y:0<=z<p4 (S (n+50))) by (unfold z;lia).
 unfold new_c,upper_res. change (2+1)%nat with 3%nat.
 transitivity (z mod p4 (S (n+50)));[|apply Z.mod_small;exact Y].
 rewrite (residue15 _ _ _ _ E). f_equal. ring.
Qed.
Lemma high_last n : new_c n mod 4=3.
Proof.
 rewrite high_value. cbv zeta.
 pose proof (size_high n) as V. pose proof (Tv_mod4 (wNF (uL2 n))) as T.
 pose proof (N.div_mod (Tv (wNF (uL2 n))) 4 ltac:(lia)) as D.
 rewrite (proj1 (proj2 (powers_high n))). lia.
Qed.
End lin3e498_value.

Module lin3e498_land.
Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e37_winc lin3e38_sz lin3e223_place Znumtheory Zpow_facts lin3e12_inv2 lin3e12_unit2 lin3e498_num
 lin3e38_win lin3e498_words lin3e481_width lin3e498_value lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem late_land n :
 Wok2 (upperP (n+45)) (n+50) (new_c n)=true.
Proof.
 pose proof (P2_ka (n+45) ltac:(lia)) as HP. fold (upperP (n+45)) in HP.
 pose proof (size_high n) as V.
 pose proof (radix_Z n) as R. pose proof (lin3e19_can.p4_pos n) as F.
 destruct (lin3e498_words.wIn_ok n) as (l1 & s1 & E1 & Hs1).
 destruct (lin3e498_words.wOut_ok n) as (l2 & s2 & E2 & Hs2).
 pose proof (pow4_Lp (n+49)) as L. rewrite (pw n 49) in L.
 change (4^N.of_nat 49)%N with 316912650057057350374175801344%N in L.
 apply (Wok2_word _ _ _ (uL2 n) l1 s1 l2 s2); try lia.
 - exact (high_last n).
 - rewrite high_mod,high_last by (try lia;apply regP2;lia).
   rewrite high_value. cbv zeta.
   set (T:=Tv (wNF (uL2 n))).
   replace (-12-3*Z.of_N (N.of_nat (upperP (n+45)))+4-
    (p4 (S (n+50))-5-3*Z.of_nat (upperP (n+45))-Z.of_N T-3))
    with (Z.of_N T+(-1)*mZ (n+50)) by (unfold mZ;rewrite <-p4_eq;lia).
   rewrite Z.mod_add by (pose proof (mZ_pos (n+50));lia).
   rewrite Z.mod_small;[apply N2Z.id|].
   pose proof (lin3e498_words.wNF_Tv n) as A. fold T in A.
   unfold mZ. rewrite <-p4_eq,(proj1 (proj2 (powers_high n))). lia.
 - apply lin3e498_words.wNF_NFu.
 - apply lin3e498_words.wNF_len.
 - exact E1.
 - exact E2.
Qed.
End lin3e498_land.

Module lin3e498_late.
Import lin3s7_blk lin3e223_place Znumtheory Zpow_facts lin3e38_fin lin3e498_cross lin3e38_win lin3e498_words lin3e69_stop lin3e481_width
 lin3e498_value lin3e498_land lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem late_high n :
 highWindow (n+45) (n+50) (n+50) (new_c n).
Proof.
 split;[apply late_land|].
 pose proof (P2_ka (n+45) ltac:(lia)) as HP. fold (upperP (n+45)) in HP.
 pose proof (size_high n) as V.
 pose proof (radix_Z n) as R. pose proof (lin3e19_can.p4_pos n) as F.
 destruct (powers_high n) as (_ & B & G & J).
 pose proof (lin3e498_words.wNF_Tv n) as T.
 pose proof (lin3e498_words.wx_Tv n) as X.
 pose proof (lin3e498_words.w4_Tv n) as Y.
 set (x:=Tv (wxL2 n)) in *. set (M:=(4^N.of_nat (S (S (n+50))))%N).
 pose proof (radix_Z (S (S (n+50)))) as ZM. fold M in ZM.
 pose proof (radix_Z (n+50)) as ZH.
 assert (Q:(0<x<M)%N) by (clear - HP J M R T V X ZM x;lia).
 assert (A:Z.to_N ((D02K (n+45)+4*new_c n) mod 4^Z.of_nat (S (S (n+50))))=(M-x)%N).
 { rewrite <-p4_eq,high_value. cbv zeta. unfold D02K. fold (upperP (n+45)).
   rewrite Z.mod_small;lia. }
 rewrite A.
 assert (D:((M-x) mod 4=0)%N).
 { pose proof (Tv_mod4 (wxL2 n)) as H. fold x in H.
   pose proof (N.div_mod x 4 ltac:(clear;lia)) as E. clear - A E H J M Q R T V X ZM x;lia. }
 apply (mwinF_word _ _ _ _ (wxL2 n) (w4L2 n));[try (clear - HP;lia)|(clear;lia)|(clear - HP;lia)|(clear - HP V R F ZH ZM G J X Y Q;lia)|exact D|(clear - Q;lia)| | | | |(clear - HP V R F ZH ZM G J X Y Q;lia)|(clear - HP V R F ZH ZM G J X Y Q;lia)|(clear - HP V R F ZH ZM G J X Y Q;lia)|..].
 - fold M. replace (M-(M-x))%N with x by lia. apply N.mod_small. clear - A D HP J M Q R V X Y ZM x;lia.
 - apply lin3e498_words.wx_NF.
 - rewrite lin3e498_words.wx_len. clear;lia.
 - apply lin3e498_words.wx_ok.
 - apply lin3e498_words.w4_NF.
 - rewrite lin3e498_words.w4_len. clear;lia.
 - apply lin3e498_words.w4_ok.
Qed.
End lin3e498_late.
