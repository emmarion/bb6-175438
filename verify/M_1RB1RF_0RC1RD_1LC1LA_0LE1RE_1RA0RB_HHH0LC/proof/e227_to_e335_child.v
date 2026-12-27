(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d27_to_e65_tail d31_to_e16_pi d40_to_r20_jumpc e115_to_e362_gate
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e22_to_e55_even
 e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e33_to_e36_yz e36_to_e78_old e38_to_e579_speed e39_to_w08_pow
 e82_to_e456_cap e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e227_place.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3w_episodes lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK
 lin3e115_entry lin3e216_room lin3e92_crossz lin3e83_law lin3e12_place lin3s3_ret lin3e92_inv lin3e89_climb lin3e9_unit lin3e9_inv lin3e221_blocks
 lin3e221_place lin3e223_place lin3e223_token lin3e227_hidden lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_hidden ka nn b t X l r Ke W0 r0 :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0 = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', lin3w_wipe.CHr (two_more ka b l)
  (Ke ++ btoks (blocks ka (i4K ka b) t)) W0 r0 -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J A E U HK HW R i w.
 destruct (lower_room _ _ _ _ K E U) as (X0 & W & G).
 pose proof (floor_out _ _ _ _ K F J E) as T.
 destruct (cross_hidden ka nn b t l r (X-2) Ke W0 r0 HK HW R K F J A E ltac:(lia))
    as (Y & S1 & B & D & P). fold i in Y,S1,B,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 destruct E as (H & _).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as V.
 fold z p in V. fold i in W,G. fold w in W,G.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. fold p.
   pose proof (KR_K ka K) as M. fold p in M. clear - D V M G X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (blocks ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as Run.
 rewrite dts_train in Run by (unfold p,PK;lia).
 split;[exact W|]. exists (walking ka (b+2) (S t) (Placed w) l r).
 split.
 - eapply progress_trans;[exact P|].
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
      by (clear - B V;lia). exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
End lin3e227_place.

Module lin3e227_walk.
Import lin3r_rules lin3r_round lin3w_episodes lin3e212_short lin3e36_resK lin3e115_entry lin3s3_ret lin3e20_asc lin3e9_inv lin3e221_blocks
 lin3e221_place lin3e223_place lin3e223_token lin3b2_rle lin3e9_ret lin3e227_place lin3e13_turn lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma hidden_walk ka nn b t X l r Bs a Rr :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 ge2 Bs -> (2<=a)%N ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', Walk (ls (two_more ka b l) (btoks (blocks ka (i4K ka b) t))) Bs a Rr
     -[tm]->+ c' /\ pairState ka (b+2) (S t) (Placed w) l r c'.
Proof.
 intros K F J A E U B V R i w.
 set (k:=N.to_nat (a-2)).
 set (W:=repeat Tp (S k)).
 assert (D:rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) (den Rr 0inf) =
   [S0]^^(N.to_nat (X-2)) *> r).
 { rewrite walk_blocks by (exact B || reflexivity).
   change (gapsR Bs (rs (repeat Tp k) (den Rr 0inf))=[S0]^^(N.to_nat (X-2)) *> r).
   rewrite lin3d40_hp.rs_rep. exact R. }
 destruct (place_hidden ka nn b t X l r (btoks Bs) W (den Rr 0inf)
   K F J A E U (btoks_ge2 Bs B) eq_refl D) as (T & c & P & H).
 split;[exact T|]. exists c. split;[|exact H].
 unfold Walk. rewrite <-ls_app3.
 replace (N.to_nat a) with (S (S k)) by (unfold k;lia).
 unfold lin3w_wipe.CHr,W in P. rewrite lin3d40_hp.rs_rep in P. exact P.
Qed.
End lin3e227_walk.

Module lin3e227_asc.
Import lin3r_rules lin3r_round lin3b1_jump lin3e212_short lin3e36_resK lin3e115_entry lin3e20_asc lin3e9_unit lin3e9_inv lin3e222_child
 lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token lin3b2_rle lin3e30_carry lin3e20_zone lin3e227_walk lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem from_ascent ka nn b t l s m g d z X z' Rt :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 (s<=2*LpN (above ka))%N ->
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s)=d)%Z ->
 AscV (upperP ka) (Z.of_N (bigToken s m)) d z X z' ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', ascent ka (two_more ka b l) (blocks ka (i4K ka b) t) s m g
     (denZ (upperP ka) z Rt) -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l (denZ (upperP ka) z' Rt) c'.
Proof.
 intros K F J A E U T D H i w. rewrite upperSize in T,D.
 set (G:=N.of_nat (afterChild ka g)).
 destruct (H s m G T eq_refl ltac:(unfold G;lia) Rt [])
    as (Gs & R1 & Bs & s1 & m1 & Ge & BN & a & Rr & Z0 & (B & _ & P) & Q & R).
 rewrite !app_nil_r in Q.
 set (L:=ls (two_more ka b l) (btoks (blocks ka (i4K ka b) t))).
 destruct (end_run L _ _ _ _ _ _ _ _ _ Q B) as (C & V & Y).
 destruct (hidden_walk ka nn b t X l _ _ _ _ K F J A E U V Y R) as (O & dst & Run & W).
 split;[exact O|]. exists dst. split;[|exact W].
 specialize (P L (den R1 0inf)).
 unfold G in P. rewrite Nat2N.id,lin3d31_orbit.phiO_N in P.
 unfold ascent,denZ. rewrite Z0,trailRuns_den,upperSize.
 exact (evstep_progress_trans _ _ _ _ P (progress_trans _ _ _ _ C Run)).
Qed.
End lin3e227_asc.

Module lin3e227_relay.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e92_inv lin3e9_unit lin3e222_child lin3e221_blocks
 lin3e221_place lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e223_eight lin3e224_class lin3e224_rear lin3e227_asc
 lin3e30_carry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition balanceAt ka i t := balanced ka (remT ka i (2+t)).
Definition nextEight i := i+8.
Definition twoExtra t := S (S t).
Definition Relay n N k i t l r c :=
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 i0K ka+3<=2*k /\ 2*k<=N /\ i+16=2*k+1 /\
 gates ka i t /\ gates ka j d /\
 exists s m u x, carryData ka i t s m /\ carryData ka j d u x /\
 c=ascent ka (pending ka N k l) (blocks ka (j+6) (twoExtra d))
    u x (newGap ka j d s m) r.
Lemma relay_guard ka i t s m u x :
 3<=ka -> gates ka i t -> gates ka (nextEight i) (twoExtra t) ->
 carryData ka i t s m -> carryData ka (nextEight i) (twoExtra t) u x ->
 let g:=newGap ka (nextEight i) (twoExtra t) s m in
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=balanceAt ka i t)%Z.
Proof.
 intros K H J A B g.
 pose proof (countdown_balance _ _ _ _ _ _ _ _ _ K H J A B) as E.
 unfold nextEight,twoExtra in E. rewrite (cycle_shift ka i t K H) in E. exact E.
Qed.
Definition upperStep ka i t z z' :=
 forall s m, carryData ka (nextEight i) (twoExtra t) s m ->
 let X:=bigToken s m in AscV (upperP ka) (Z.of_N X) (balanceAt ka i t) z X z'.
Theorem relay_step n N k i t nn l z z' Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 gates ka h f -> upperStep ka i t z z' ->
 Relay n N k i t l (denZ (upperP ka) z Rt) c ->
 exists mid dst w,
 PairInv n N (S k) (S f) (Placed w) l (denZ (upperP ka) z' Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) j d l (denZ (upperP ka) z' Rt) dst.
Proof.
 intros ka j d h f J F Y T H (I & _ & L & G & A & s & m & u & x & B & C & ->).
 fold ka j d f in I,G,A,B,C |- *.
 assert (I0:i0K ka+1<=2*k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=basePair ka k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,basePair,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,basePair,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,basePair;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,basePair,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (H u x C) as Asc.
 set (r:=denZ (upperP ka) z' Rt).
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact (proj1 (proj1 T))).
 destruct (from_ascent ka nn b f (pending ka N (S k) l) u x _ _ _ _ _ Rt
   K F ltac:(lia) E3 M U (proj1 C) D Asc) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:PairInv n N (S k) (S f) (Placed W) l r mid).
 { unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I0)).
   split;[lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 rewrite <-E2 in T.
 destruct (finish_cycle n N k nn f W l r mid (upperP ka) I0 J F Y T Q V Inv)
   as (_ & _ & s' & m' & C' & Run).
 fold ka b in C',Run. rewrite E2 in C',Run,T.
 exists mid. eexists. exists W. split;[exact Inv|]. split.
 - rewrite (split_pending ka N k l I0 ltac:(unfold fourMore in J;lia)). exact P.
 - split;[exact Run|]. unfold Relay. cbv zeta. fold ka d h f.
   split;[unfold fourMore;lia|]. split;[exact J|]. split;[unfold fourMore,j,nextEight;lia|].
   split;[exact A|]. split;[exact T|]. exists u,x,s',m'. exact (conj C (conj C' eq_refl)).
Qed.
End lin3e227_relay.

Module lin3e228_capacity.
Import lin3e92_inv lin3e33_lean lin3e35_hcr lin3e223_place lin3e223_cycle lin3e38_k2 Znumtheory Zpow_facts lin3e18_geo lin3e27_geo lin3e38_fin
 lin3e224_class lin3e224_guard lin3e224_margin lin3e38_up.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma affine_next ka x :
 balanced ka (T4 (crK ka) x) = lam2*balanced ka x+kap2K ka.
Proof.
 apply (proj2 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _)).
 rewrite !factor_balance.
 replace (vv (crK ka) (T4 (crK ka) x)) with (lam2*vv (crK ka) x).
 - ring.
 - pose proof (step_delta (crK ka) x) as E. unfold vv,lam2 in *. lia.
Qed.
Definition checkAt ka i t :=
 gates ka i t /\ margin ka i t /\ largeExp ka i t.
Lemma upper_range ka d :
 upperOK ka d -> d<=M2K ka.
Proof.
 intros (_ & _ & Band & _).
 unfold M2K. apply Z.div_le_lower_bound;[lia|].
 unfold D02K,upperP in Band. lia.
Qed.
Lemma forward_capacity ka i t j :
 (3<=ka)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 let V:=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t))) in
 let C:=vL lam2 (kap2K ka) (M2K ka) in
 capL lam2 C V (17*j).
Proof.
 intros K. revert i t. induction j as [|j IH];intros i t H V C.
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   pose proof (upper_range _ _ (upper_guard _ _ _ K G M E)) as A.
   unfold capL. change (1*V<=1*C). unfold V,C.
   rewrite !Z.mul_1_l. exact (vL_mono' lam2 ltac:(unfold lam2;lia) _ _ _ A).
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   pose proof (upper_guard _ _ _ K G M E) as U.
   assert (P:0<=C).
   { eapply Z.le_trans;[exact (proj2 (proj2 (proj2 U)))|].
     apply (vL_mono' lam2 ltac:(unfold lam2;lia)). exact (upper_range _ _ U). }
   replace (17*S j)%nat with (17*j+17)%nat by lia.
   apply (capL_dn lam2 ltac:(unfold lam2;lia) 17 (proj1 exp_lam2) (proj2 exp_lam2) C V (17*j)%nat P).
   specialize (IH (i+8)%nat (S (S t))).
   assert (L:forall a, (a<=j)%nat -> checkAt ka (i+8+8*a) (S (S t)+2*a)).
   { intros a A. replace (i+8+8*a)%nat with (i+8*S a)%nat by lia.
     replace (S (S t)+2*a)%nat with (t+2*S a)%nat by lia. apply H. lia. }
   specialize (IH L). cbv zeta in IH.
   rewrite (cycle_shift _ _ _ K G),affine_next in IH.
   rewrite (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _ ) eq_refl) in IH.
   exact IH.
Qed.
Theorem capacity_guard ka i t j rs :
 (3<=ka)%nat -> (length rs<=17*j)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 lin3e38_up.capSb lam2 (kap2K ka) (M2K ka) (balanced ka (remT ka i (2+t))) rs=true.
Proof.
 intros K L H. unfold lin3e38_up.capSb. apply Z.leb_le.
 pose proof (forward_capacity ka i t j K H) as C.
 destruct (H 0%nat ltac:(lia)) as (A & M & E). rewrite !Nat.add_0_r in A,M,E.
 pose proof (proj2 (proj2 (proj2 (upper_guard _ _ _ K A M E)))) as P.
 clear H. induction L as [|m L IH].
 - exact C.
 - apply IH. exact (capL_mono lam2 ltac:(unfold lam2;lia) _ _ m P C).
Qed.
End lin3e228_capacity.

Module lin3e228_free.
Import lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3e27_merge lin3e9_unit lin3e9_inv lin3m2_ahalf lin3e223_place lin3e223_cycle lin3e224_guard
 lin3e224_cross lin3e38_fin lin3e224_class lin3e34_tr lin3e38_inv lin3e227_relay lin3e30_carry lin3e38_k2 lin3e227_upper lin3e228_capacity lin3e27_geo
 lin3e38_up.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition hasSpace (st:lst) :=
 match st with (_,_,Some _,Some _) => False | _ => True end.
Definition putL ka d (st:lst) : lst :=
 let '(rs,G,a,b):=st in let P:=upperP ka in
 let l:=newLv (KR P) d rs in let x:=last l 0 in
 match a with
 | None => (l,bigSix ka,Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g =>
   let A:=128*4^Z.of_nat P in let q:=(2*S P+2)%nat in
   (removelast l,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)-Z.of_nat (cOv q))))
 end.
Lemma easy_output ka d st X :
 hasSpace st -> capSb lam2 (kap2K ka) (M2K ka) d (rsOf st)=true ->
 upP (upperP ka) lam2 (kap2K ka) (M2K ka) (fun _ _ _ => None) 0 0 0
 (Z.of_N X) d (Some st) []=Some (X,putL ka d st,[]).
Proof.
 destruct st as [[[rs G] [g|]] [b|]];intros H E;[contradiction|..].
 all: change (capSb lam2 (kap2K ka) (M2K ka) d rs=true) in E;
   unfold upP,upL;cbv zeta;rewrite E,N2Z.id;reflexivity.
Qed.
Definition advance ka i t st := putL ka (balanceAt ka i t) st.
Definition Aligned ka i t st := UpPre ka (balanceAt ka i t) st.
Lemma next_value ka i t : (3<=ka)%nat -> gates ka i t ->
 balanceAt ka (nextEight i) (twoExtra t)=lam2*balanceAt ka i t+kap2K ka.
Proof.
 intros K H. unfold balanceAt,nextEight,twoExtra.
 rewrite (cycle_shift _ _ _ K H). apply affine_next.
Qed.
Lemma align_next ka i t st : (3<=ka)%nat -> gates ka i t ->
 checkAt ka (nextEight i) (twoExtra t) ->
 UpInv ka st ->
 (match rsOf st with []=>True | x::_=>x=balanceAt ka i t end) ->
 Aligned ka (nextEight i) (twoExtra t) st.
Proof.
 intros K G (T & M & E) U H.
 destruct (upper_guard _ _ _ K T M E) as (C & L & _ & V).
 split;[exact U|]. unfold First. split;[exact C|]. split;[exact L|].
 destruct (rsOf st) as [|x xs];[exact V|]. rewrite H. exact (next_value _ _ _ K G).
Qed.
Theorem upper_free ka i t st j :
 (3<=ka)%nat -> Aligned ka i t st -> hasSpace st ->
 (length (rsOf st)<=17*j)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 checkAt ka (nextEight i) (twoExtra t) ->
 let st':=advance ka i t st in
 Aligned ka (nextEight i) (twoExtra t) st' /\
 upperStep ka i t (zone ka st) (zone ka st').
Proof.
 intros K P S0' L W T st'.
 pose proof (capacity_guard _ _ _ _ _ K L W) as C.
 assert (U:forall X:N,
   AscV (upperP ka) (Z.of_N X) (balanceAt ka i t) (zone ka st) X (zone ka st') /\
   UpInv ka st' /\ match rsOf st' with []=>True | x::_=>x=balanceAt ka i t end).
 { intro X. exact (upP_ok _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      (lvk2_K ka K) ltac:(intros;discriminate) _ _ _ _ _ _ _
      (easy_output ka (balanceAt ka i t) st X S0' C) P). }
 destruct (U 0%N) as (_ & V & H).
 pose proof (W 0%nat ltac:(lia)) as G. rewrite !Nat.add_0_r in G.
 split;[exact (align_next _ _ _ _ K (proj1 G) T V H)|].
 intros s m _. exact (proj1 (U (bigToken s m))).
Qed.
End lin3e228_free.

Module lin3e228_loop.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e20_zone lin3e36_resK lin3e83_law lin3e92_inv lin3e35_wok lin3e221_place lin3e221_full lin3e221_loop
 lin3e221_next lin3e223_place lin3e223_cycle lin3e224_class lin3e227_relay lin3e227_upper lin3e228_capacity lin3e38_up lin3e228_free lin3e224_margin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition window ka i t j :=
 largeExp ka i t /\ 2<=j /\ margin ka (i+8*j) (t+2*j).
Lemma window_checks ka i t j : 3<=ka -> window ka i t j ->
 forall a, a<=j -> checkAt ka (i+8*a) (t+2*a).
Proof.
 intros K (E & J & B) a A.
 set (u:=i+8*a). set (v:=t+2*a).
 assert (D:largeExp ka u v) by (unfold largeExp,u,v in *;lia).
 assert (M:margin ka u v) by (unfold margin,smallIndex,u,v in *;lia).
 split;[|exact (conj M D)].
 assert (T:forall x y, 4*u+8*y<=4*x+8*v -> x<=u+6 -> y<=v+2 -> mergeOK ka x y).
 { intros x y L X Y. apply regular_index;[exact K| |].
   - unfold valOKh,hK. unfold largeExp in D. destruct (Nat.odd ka);lia.
   - unfold smallIndex. unfold margin,smallIndex in M. lia. }
 split;[apply T;lia|]. split;[apply T;lia|].
 split;[exact (proj1 (T (u+4) (S v) ltac:(lia) ltac:(lia) ltac:(lia)))|apply T;lia].
Qed.
Lemma window_fits ka k i t j : i0K ka+3<=2*k -> i+16=2*k+1 ->
 window ka i t j -> fitsK ka (basePair ka k+10).
Proof.
 intros I H (_ & J & B). unfold fitsK,basePair,PbK.
 unfold margin,smallIndex,pK in B. lia.
Qed.
Definition Loop n N k i t l Rt st c :=
 let ka:=level n in
 Aligned ka i t st /\ Relay n N k i t l (denZ (upperP ka) (zone ka st) Rt) c.
Theorem loop_step n N k i t l Rt st c j :
 let ka:=level n in let st':=advance ka i t st in
 2*fourMore k<=N -> window ka i t j -> length (rsOf st)<=17*j ->
 hasSpace st -> Loop n N k i t l Rt st c ->
 exists mid dst w,
 PairInv n N (S k) (S (twoExtra (twoExtra t))) (Placed w) l
   (denZ (upperP ka) (zone ka st') Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Loop n N (fourMore k) (nextEight i) (twoExtra t) l Rt st' dst.
Proof.
 intros ka st' J W L B (A & R).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (T:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 destruct (upper_free ka i t st j K A B L H T) as (U & X).
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M X R)
   as (mid & dst & w & P & Y & Z0 & V).
 exists mid,dst,w. exact (conj P (conj Y (conj Z0 (conj U V)))).
Qed.
End lin3e228_loop.

Module lin3e228_two.
Import lin3r_rules lin3e221_loop lin3e221_next lin3e223_cycle lin3e224_class lin3e34_tr lin3e227_relay lin3e8_arith lin3e38_up lin3e228_free
 lin3e224_margin lin3e11_inv lin3e228_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition twice (f:nat->nat) x := f (f x).
Definition twoTurns ka i t st :=
 advance ka (nextEight i) (twoExtra t) (advance ka i t st).
Definition trainOnly (st:lst) := match st with (_,_,Some _,None)=>True | _=>False end.
Definition bothPresent (st:lst) := match st with (_,_,Some _,Some _)=>True | _=>False end.
Lemma after_two ka i t st : trainOnly st ->
 hasSpace st /\ hasSpace (advance ka i t st) /\
 length (rsOf (advance ka i t st))=length (rsOf st) /\
 length (rsOf (twoTurns ka i t st))=S (length (rsOf st)) /\
 bothPresent (twoTurns ka i t st).
Proof.
 destruct st as [[[rs G] [g|]] [b|]]; intro H;try contradiction.
 unfold twoTurns,advance,putL. cbv zeta.
 split;[exact I|]. split;[exact I|].
 cbn [rsOf fst]. unfold newLv. repeat rewrite trR_length || rewrite map_length || rewrite removelast_length.
 split;[lia|]. split;[lia|exact I].
Qed.
Lemma window_next ka i t j : window ka i t (S j) -> 2<=j ->
 window ka (nextEight i) (twoExtra t) j.
Proof.
 unfold window,nextEight,twoExtra,largeExp,margin,smallIndex. lia.
Qed.
Theorem two_turns n N k i t l Rt st c j :
 let ka:=level n in let st':=twoTurns ka i t st in
 2*twice fourMore k<=N -> window ka i t (S j) -> 2<=j ->
 length (rsOf st)<=17*j -> trainOnly st -> Loop n N k i t l Rt st c ->
 bothPresent st' /\ length (rsOf st')=S (length (rsOf st)) /\
 exists c1 c2,
 c -[tm]->+ c1 /\ c1 -[tm]->+ c2 /\
 Loop n N (fourMore k) (nextEight i) (twoExtra t) l Rt (advance ka i t st) c1 /\
 Loop n N (twice fourMore k) (twice nextEight i) (twice twoExtra t) l Rt st' c2.
Proof.
 intros ka st' J W A L T H.
 destruct (after_two ka i t st T) as (U & V & M & R & B).
 split;[exact B|]. split;[exact R|].
 destruct (loop_step n N k i t l Rt st c (S j)
   ltac:(unfold twice,fourMore in J;unfold fourMore;lia) W ltac:(lia) U H)
  as (mid & c1 & w & _ & P & Q & Y).
 destruct (loop_step n N (fourMore k) (nextEight i) (twoExtra t) l Rt (advance ka i t st)
   c1 j J (window_next _ _ _ _ W A) ltac:(rewrite M;exact L) V Y)
  as (last & c2 & v & _ & P' & Q' & Z0).
 exists c1,c2. exact (conj (progress_trans _ _ _ _ P Q)
   (conj (progress_trans _ _ _ _ P' Q') (conj Y Z0))).
Qed.
End lin3e228_two.

Module lin3e259_block.
Import lin3e227_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pairsAt A Q := 8*A+4*Q.
Definition indexAt A Q := 2*pairsAt A Q-15.
Definition waitingAt A Q := 4*A+2*Q-6.
Definition currentR ka A Q := balanceAt ka (indexAt A Q) (waitingAt A Q).
Local Opaque balanceAt.
End lin3e259_block.

Module lin3e330_generate.
Import lin3b2_rle lin3b2_sim lin3e221_full lin3e25_stop lin3e108_l1s lin3e213_pair lin3e220_choice.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition start_gap ka h f := N.of_nat (countM ka (h+2) (S (2+f))+3).
Definition start_runs ka h f w (R:list run) :=
 rle_cells (lin3s10_core.WOvC (sizeM ka)) ++
 (S0,N.of_nat (residueM ka (h+2) (2+S f) w))::R.
Lemma start_den ka h f w R :
 frozenM ka (h+2) (S f) w (den R 0inf) = den (start_runs ka h f w R) 0inf.
Proof.
 unfold start_runs,frozenM. rewrite WOvR_den. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Definition generated ka h f i t ms w R :=
 runsL ka (trlO ka i t (start_gap ka h f) [] ms) (start_runs ka h f w R).
End lin3e330_generate.

Module lin3e334_value.
Import lin3r_rules lin3e20_zone lin3e223_place lin3e227_relay lin3e221_full lin3e221_place lin3e115_entry lin3e223_token lin3e213_pair lin3e220_choice
 lin3e227_asc lin3e224_rear lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e36_res lin3e36_resK lin3e224_balance lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition child_value ka j d :=
 let x:=remT ka j (2+d) in
 ((outputPsi ka x + 5*outputMass ka x)/15+6)%Z.
Definition placed_at ka j d h f :=
 lowerGap ka h f (Z.to_N (child_value ka j d)).
Lemma place_value ka j d h f u x :
 3<=ka -> gates ka j d -> carryData ka j d u x ->
 lowerGap ka h f (bigToken u x) = placed_at ka j d h f.
Proof.
 intros K G C. destruct (carry_data _ _ _ _ _ K G C) as [_ [B _]].
 unfold placed_at,child_value. cbv zeta in B. rewrite <-B,Z.mul_comm,Z.div_mul by lia.
 replace (Z.to_N (Z.of_N (bigToken u x)-6+6)) with (bigToken u x) by lia.
 reflexivity.
Qed.
Theorem relay_value n N k i t nn l z z' Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 enables ka h f -> mergeOK ka (h+2) (S f) -> upperStep ka i t z z' ->
 Relay n N k i t l (denZ (upperP ka) z Rt) c ->
 exists dst, c -[tm]->+ dst /\
 PairInv n N (S (S k)) (S f) (Returned (countM ka (h+2) (S (2+f)))) l
    (frozenM ka (h+2) (S f) (placed_at ka j d h f) (denZ (upperP ka) z' Rt)) dst.
Proof.
 intros ka j d h f J F Y T T2 H (I & _ & L & G & A & s & m & u & x & B & C & ->).
 fold ka j d f in I,G,A,B,C |- *.
 assert (I0:i0K ka+1<=2*k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=basePair ka k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,basePair,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,basePair,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,basePair;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,basePair,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (H u x C) as Asc.
 set (r:=denZ (upperP ka) z' Rt).
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact T).
 destruct (from_ascent ka nn b f (pending ka N (S k) l) u x _ _ _ _ _ Rt
   K F ltac:(lia) E3 M U (proj1 C) D Asc) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:PairInv n N (S k) (S f) (Placed W) l r mid).
 { unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I0)).
   split;[lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 fold ka b in V. unfold fourMore in J.
 destruct (ample_guard ka _ _ _ (upperP ka) K T2 ltac:(lia) V) as (O & _).
 assert (L1:i6K ka (basePair ka (S k))=h+2)
   by (rewrite (proj1 (base_next _ _ I0));unfold i6K,b,basePair in *;lia).
 assert (Move:PairMove n (S k) (S f) (Placed W) sameR (S f)
   (Returned (countM ka (h+2) (S (2+f)))) (frozenM ka (h+2) (S f) W)).
 { rewrite <-L1. apply (FullMove n (S k) nn);fold ka;
     [exact F|rewrite (proj1 (base_next _ _ I0));unfold b in *;lia|rewrite L1;exact T2|rewrite L1;exact O]. }
 destruct (pair_step n N (S k) _ _ _ _ _ _ l r mid ltac:(lia) Move Inv) as (dst & Path & End).
 exists dst. split.
 2: { rewrite <- (place_value ka j d h f u x K A C). exact End. }
 rewrite (split_pending ka N k l I0 ltac:(lia)). exact (progress_trans _ _ _ _ P Path).
Qed.
End lin3e334_value.

Module lin3e334_record.
Import lin3e227_relay lin3e259_block lin3e334_value.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition emitted ka A Q :=
 placed_at ka (nextEight (indexAt A Q)) (twoExtra (waitingAt A Q))
 (indexAt A (Q+2)) (waitingAt A (Q+2)).
Local Opaque balanceAt.
End lin3e334_record.

Module lin3e333_return.
Import lin3e35_kap lin3e92_inv lin3e0_fastphi lin3e220_choice lin3e220_merge lin3e330_generate lin3e42_fast lin3e83_law lin3e332_fast.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition powA n := p2 (2*Z.of_nat n).
Definition powB n := p2 (4*Z.of_nat n).
Lemma powA_eq n : powA n=4^Z.of_nat n.
Proof. unfold powA. rewrite p2_pow,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma powB_eq n : powB n=16^Z.of_nat n.
Proof. unfold powB. rewrite p2_pow,Z.pow_mul_r by lia. reflexivity. Qed.
Definition fastL n := Z.of_N (LpF n).
Definition fastK n := 24*fastL n-9*Z.of_nat n-4.
Definition fastC n := -12*fastL n-3*Z.of_nat n-16.
Definition costC n := (8*powB (S n)-30*powA (S n)-8)/15.
Definition fastO n :=
 -32*(shift (fastK n+fastC n) (2*Z.of_nat n) - costC n)
 +2048*powA (2*S n-3)+12-4*Z.of_nat (2*S n+2)-8+
 (8*fastL n+11*Z.of_nat n+42).
Lemma fastK_eq n : fastK n=KRf n.
Proof. unfold fastK,fastL. rewrite LpF_eq. reflexivity. Qed.
Lemma fastO_eq n : fastO n=OGf n.
Proof.
 unfold fastO,fastC,fastL,costC. rewrite shift_ok. fold (powA n).
 rewrite !powA_eq,powB_eq,LpF_eq,fastK_eq.
 rewrite (Z.mul_comm (KRf n+_)). reflexivity.
Qed.
Definition fastR ka i j :=
 (fastK (PK ka)+6-quick ka i j)/3.
Definition fastGain ka i j :=
 let n:=PK ka in let r:=fastR ka i j in
 shift (128*r) (2*Z.of_nat n)+r+fastO n.
Lemma fastGain_eq ka i j : (3<=ka)%nat -> fastGain ka i j=gainM ka i j.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold fastGain,fastR. cbv zeta. rewrite shift_ok. fold (powA (PK ka)).
 rewrite powA_eq,fastO_eq,fastK_eq,quick_eq,OGf_eq,KRf_eq by exact A.
 unfold gainM,remT. ring.
Qed.
Lemma numeric_gap ka h f : (3<=ka)%nat ->
 start_gap ka h f =
 (Z.to_N (fastGain ka (h+2) (S (2+f))-3)+3)%N.
Proof.
 intro K. rewrite fastGain_eq by exact K. unfold start_gap,countM.
 rewrite Nat2N.inj_add. lia.
Qed.
End lin3e333_return.

Module lin3e335_money.
Import lin3e35_kap lin3e0_fastphi lin3e35_hcr lin3e42_fast lin3e332_fast lin3e333_return lin3e27_law lin3e16_child lin3e83_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fastE p := fastO p-(8*fastL p+11*Z.of_nat p+42).
Definition fastU p := 8*fastL p-3*Z.of_nat p-4.
Definition fastCR ka := 1020*p2 (Z.of_nat (PbK ka))+17170*powA ka-1819.
Definition scaled p x := shift (128*x) (2*Z.of_nat p).
Definition child_scale p := (2*p+3+2)%nat.
Definition scaledF p x := shift x (2*Z.of_nat (child_scale p)).
Definition fastCD p :=
 22*powB (child_scale p)-120*(Z.of_nat (2*p+3)+3)*(powA (child_scale p)+1)-127.
Lemma fastE_eq p : fastE p=PEf p.
Proof. unfold fastE,fastL. rewrite fastO_eq,LpF_eq. unfold OGf,Lz. ring. Qed.
Lemma fastU_eq p : fastU p=UKf p.
Proof. unfold fastU,fastL. rewrite LpF_eq. reflexivity. Qed.
Lemma fastCR_eq ka : fastCR ka=crK ka.
Proof. unfold fastCR. rewrite p2_pow,powA_eq. reflexivity. Qed.
Lemma scaled_eq p x : scaled p x = 128*4^Z.of_nat p*x.
Proof. unfold scaled. rewrite shift_ok. fold (powA p). rewrite powA_eq. ring. Qed.
Lemma scaledF_eq p x : scaledF p x = x*FF (2*p+3).
Proof. unfold scaledF. rewrite shift_ok. fold (powA (child_scale p)). rewrite powA_eq. reflexivity. Qed.
Lemma fastCD_eq p : fastCD p=CD p.
Proof.
 unfold fastCD. rewrite powB_eq,powA_eq.
 replace 16 with (4^2) by reflexivity. rewrite <-Z.pow_mul_r by lia.
 rewrite (Z.mul_comm 2),Z.pow_mul_r by lia. reflexivity.
Qed.
End lin3e335_money.

Module lin3e335_child.
Import lin3e35_kap lin3e92_inv lin3e0_fastphi lin3e42_fast lin3e332_fast lin3e333_return lin3e334_value lin3e224_balance lin3e38_cyc lin3e223_token
 lin3e335_money.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition child_fast ka x :=
 let p:=PK ka in let c:=fastCR ka in
 let a:=1021*x+4*c in let b:=256*a+c in let r:=1021*b+4*c in
 let og:=fastO p in let y:=scaled p r in
 let delta:=y+fastE p-
   (scaled p a+a+og-4-fastK p+4*b-fastU p-4) in
 let psi:=fastCD p-scaledF p (30*delta) in
 let mass:=3*(y+r+og-3-delta)+2*powA (child_scale p)+12*Z.of_nat (2*p+3)+55 in
 (psi+5*mass)/15+6.
Lemma child_fast_eq ka x : (3<=ka)%nat ->
 child_fast ka x=(outputPsi ka x+5*outputMass ka x)/15+6.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold child_fast. cbv zeta. rewrite fastCR_eq,fastCD_eq,scaledF_eq,
  !scaled_eq,fastO_eq,fastE_eq,fastU_eq,fastK_eq,powA_eq.
 rewrite OGf_eq,PEf_eq,UKf_eq,KRf_eq by exact A.
 change (4^Z.of_nat (child_scale (PK ka))) with (FFK ka).
 unfold outputPsi,outputMass,deltaIn,childR,placeR,fullR.
 f_equal. f_equal. ring.
Qed.
Lemma fastR_eq ka i j : (3<=ka)%nat -> fastR ka i j = remT ka i j.
Proof.
 intro K. unfold fastR,remT. rewrite fastK_eq,quick_eq.
 rewrite (KRf_eq (PK ka) (regA_PL ka 0 K)). reflexivity.
Qed.
Definition fastW ka j d h f :=
 Z.max 0 (Z.max 0 (child_fast ka (fastR ka j (2+d)))+2-32*fastL (PK ka)+
  12*Z.of_nat (PK ka)+4*fastR ka h (2+f)).
Lemma fastW_eq ka j d h f : (3<=ka)%nat ->
 fastW ka j d h f=Z.of_nat (placed_at ka j d h f).
Proof.
 intro K. unfold fastW,placed_at,lowerGap,lin3e334_value.child_value,fastL.
 rewrite !fastR_eq,child_fast_eq,LpF_eq by exact K. lia.
Qed.
End lin3e335_child.
