(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import c7_to_e531_head e22_aend_to_aend e28_to_e28_merge e28_to_xs8_can e35_to_e702_origin e89_to_e493_accept e9_to_e16_pi.
From L3 Require lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e485_value.
Local Open Scope Z_scope.
Lemma radix e : Z.of_N (4^N.of_nat e)=4^Z.of_nat e.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
End lin3e485_value.

Module lin3e509_shift.
Import lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e35_mwin lin3e503_base lin3e503_back.
Theorem shifted_ok x h : (2<=h)%nat -> x mod 64=32 ->
 okW (lowW x h) ->
 okb (lowW (4*x+32) (S h))=true /\ okb (lowW (4*(4*x+28)) (h+1))=true.
Proof.
 intros H D O. set (k:=(h-2)%nat).
 replace h with (k+2)%nat in O by (unfold k;lia).
 rewrite lowW_app in O. change (4^N.of_nat 2) with 16 in O.
 rewrite (lowW_mod x 2) in O. change (4^N.of_nat 3) with 64 in O. rewrite D in O.
 pose proof (N.div_mod x 64 ltac:(lia)) as T. rewrite D in T.
 assert (Q:x/16=4*(x/64)+2) by (symmetry;apply (N.div_unique _ _ _ 0);lia).
 rewrite Q in O.
 split.
 - replace (S h) with (k+3)%nat by (unfold k;lia). rewrite lowW_app.
   change (4^N.of_nat 3) with 64. rewrite (lowW_mod _ 3).
   change (4^N.of_nat 4) with 256.
   replace ((4*x+32) mod 256) with 160 by (apply (N.mod_unique _ _ (x/64));(clear - D T;lia)).
   replace ((4*x+32)/64) with (4*(x/64)+2) by (apply (N.div_unique _ _ _ 32);(clear - D T;lia)).
   destruct (ok_complete _ (improve (lowW (4*(x/64)+2) k) (lowW 32 2) (lowW 160 3) eq_refl eq_refl
     ltac:(vm_compute;split;congruence) (NF_lowW _ _) O)) as (a & b & E). exact (okS_okb _ _ _ E).
 - assert (B:okW (lowW (4*(4*x+28)) (k+4))).
   { rewrite lowW_app. change (4^N.of_nat 4) with 256.
     rewrite (lowW_mod _ 4). change (4^N.of_nat 5) with 1024.
     replace ((4*(4*x+28)) mod 1024) with 624 by (apply (N.mod_unique _ _ (x/64));(clear - D T;lia)).
     replace ((4*(4*x+28))/256) with (4*(x/64)+2) by (apply (N.div_unique _ _ _ 112);(clear - D T;lia)).
     exact (improve (lowW (4*(x/64)+2) k) (lowW 32 2) (lowW 624 4) eq_refl eq_refl ltac:(vm_compute;split;congruence) (NF_lowW _ _) O). }
   destruct (ok_complete _ (lin3e28_merge.short_word (k+4) (h+1) _ ltac:(unfold k;lia) B)) as (a & b & E).
   exact (okS_okb _ _ _ E).
Qed.
End lin3e509_shift.

Module lin3e493_window.
(* A landing word and the two low words read by a merge. The second
   digit may not be 3. The first digit is unrestricted. *)
Import List lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e28_crit lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_cst
 lin3e35_wok lin3e92_wok lin3e485_value lin3e509_shift.
Local Notation B h := (4^N.of_nat h).

Definition ready (h:nat) (x:N) :=
  x mod 64 = 32 /\ okW (lowW x h) /\
  4*x+28+B h <= B (S (S h)) /\ ((4*x+28)/B h) mod 4 <> 3.

Lemma space k h : (3<=k)%nat -> (k+4<=h)%nat ->
  4*N.of_nat (2*PK k+1)+7<=B (k+4) /\ 5*N.of_nat (2*PK k+1)+16<B h.
Proof.
  intros K H. pose proof (P_l k). pose proof (lK_4 k ltac:(lia)).
  assert (B (k+4)<=B h) by (apply N.pow_le_mono_r; lia).
  replace (N.of_nat (k+4)) with (N.of_nat k+4) in * by lia.
  rewrite N.pow_add_r in *. change (4^4) with 256 in *. lia.
Qed.

Lemma read k h x : (3<=k)%nat -> (k+4<=h)%nat ->
  (2*(k+4)+h+2<=PK k)%nat -> ready h x ->
  mwin true (PK k) (k+4) h (B (S (S h))-(4*x+28)) = true.
Proof.
  intros K H P (R & O & U & Top).
  destruct (shifted_ok x h ltac:(lia) R O) as [G J].
  destruct (space k h K H) as [S1 S2].
  set (M:=B (S (S h))) in *.
  assert (E : M=4*B (S h)) by apply pow4_S.
  assert (F : B (S h)=4*B h) by apply pow4_S.
  assert (V : (4*x+32) mod 64=32).
  { pose proof (N.div_mod x 64 ltac:(lia)).
    clear - H0 R. symmetry. apply (N.mod_unique _ _ (4*(x/64)+2)); lia. }
  assert (T : crB4 (S (PK k)) (S h) (4*x+32)=true).
  { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
    pose proof (Tv_lowW (4*x+32) (S h)) as L. fold M in L |- *.
    rewrite (N.mod_small _ M) in L by (clear - U S2;lia). clear - L U S2;lia. }
  assert (D : (M-(4*x+28)) mod 4=0).
  { replace (M-(4*x+28)) with ((B (S h)-x-7)*4) by (clear - E;lia).
    apply N.Div0.mod_mul. }
  clear - K H P T V J D Top U S1 S2 M.
  unfold mwin. cbv zeta. fold M.
  replace ((M+4-(M-(4*x+28))) mod M) with (4*x+32)
    by (replace (M+4-(M-(4*x+28))) with (4*x+32) by (clear - U S2;lia); symmetry; apply N.mod_small; clear - U S2;lia).
  replace ((M-(M-(4*x+28))) mod M) with (4*x+28)
    by (replace (M-(M-(4*x+28))) with (4*x+28) by (clear - U S2;lia); symmetry; apply N.mod_small; clear - U S2;lia).
  rewrite T,J,D,V.
  rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
  clear - K H P Top U S1 S2. repeat split; try reflexivity; try assumption; lia.
Qed.

(* The coordinate change is valid across a carry, even for a signed x.
   Converting the result to N requires a separate room check. *)
Local Open Scope Z_scope.
Lemma phase k h x :
  (3<=k)%nat -> (S h<=PK k)%nat ->
  let P:=PK k in let r:=(AP P+1-x) mod mZ h in
  exists q, 12*Z.of_nat P+16+4*r = q*4^Z.of_nat (S (S h)) - (4*x+28).
Proof.
  intros K H P r. set (M:=4^Z.of_nat (S (S h))).
  assert (E : M=4*mZ h) by
    (unfold M,mZ; rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia; reflexivity).
  assert (G : (M | 4^Z.of_nat (S P))) by (apply pow_div92; unfold P; lia).
  destruct G as [q G]. pose proof (AP_K k K) as A. fold P in A.
  pose proof (pow4_L P) as L. pose proof (mZ_pos h).
  exists (8*q-(AP P+1-x)/mZ h).
  unfold r. rewrite Z.mod_eq by lia. rewrite E in G |- *. ring_simplify in G. ring_simplify. lia.
Qed.

Lemma flip k h x :
  (3<=k)%nat -> (S h<=PK k)%nat -> ready h x ->
  let P:=PK k in let r:=(AP P+1-Z.of_N x) mod mZ h in
  Z.to_N ((12*Z.of_nat P+16+4*r) mod 4^Z.of_nat (S (S h))) =
    (B (S (S h))-(4*x+28))%N.
Proof.
  intros K H (_ & _ & U & _) P r.
  destruct (phase k h (Z.of_N x) K H) as [q D]. fold P r in D.
  assert (T:(0<B h)%N) by (pose proof (N.pow_nonzero 4 (N.of_nat h) ltac:(lia));lia).
  apply N2Z.inj_lt in T. apply N2Z.inj_le in U.
  rewrite !N2Z.inj_add,N2Z.inj_mul,radix in U.
  apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound; lia).
  rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite N2Z.inj_add,N2Z.inj_mul,radix; lia).
  rewrite N2Z.inj_add,N2Z.inj_mul,radix. symmetry.
  apply (Z.mod_unique _ _ (q-1)); [left; lia|ring_simplify; lia].
Qed.
End lin3e493_window.

Module lin3e493_word.
Import List lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_wok lin3e92_wok lin3e493_slack lin3e493_window.
Local Notation B h := (4^N.of_nat h).

(* Leave the leading digit unrestricted. A free second digit suffices
   for one unit of space at position h. *)
Lemma first_two a b v h :
  length (a::b::v) = S h -> tdg b <= 2 ->
  let u := Tv (a::b::v) in
  u+B h<=B (S (S h)) /\ (u/B h) mod 4 <> 3 /\ (a=pA -> B h<=u).
Proof.
  intros Len D u. cbn [length] in Len. assert (V:S (length v)=h) by lia.
  pose proof (Tv_bnd v) as U. rewrite V in U. pose proof (tdg_le a).
  assert (E:u=(tdg b+tdg a*4)*B h+Tv v).
  { unfold u. cbn [Tv length]. rewrite V,pow4_S. ring. }
  rewrite E, !pow4_S. split; [nia|]. split.
  - replace (((tdg b+tdg a*4)*B h+Tv v)/B h) with (tdg b+tdg a*4).
    + rewrite N.Div0.mod_add,N.mod_small by lia. lia.
    + apply (N.div_unique _ _ _ (Tv v)); [lia|ring].
  - intros ->. change (tdg pA) with 3. nia.
Qed.

Lemma word_ready a b p m h :
  let w := digit (a::b::p) m in
  length w=h -> NF w -> okW w -> tdg b<=2 ->
  ready h (Tv w) /\ (a=pA -> B h<=4*Tv w+28).
Proof.
  intros w L F O D.
  set (v:=p++altT [] m).
  assert (W : w=(a::b::v)++[pB;pD]).
  { unfold w,v,digit,body. cbn [app]. rewrite <-app_assoc,altT_app. reflexivity. }
  assert (Len : length (a::b::v++[pB;pC;pA])=S h).
  { rewrite W in L. cbn [length app] in *. rewrite !length_app in *. cbn [length] in *. lia. }
  pose proof (first_two _ _ _ _ Len D) as (T & S0 & A).
  assert (E : Tv (a::b::v++[pB;pC;pA])=4*Tv w+28).
  { rewrite W. change (Tv ((a::b::v)++[pB;pC;pA])=4*Tv ((a::b::v)++[pB;pD])+28).
    rewrite !lin3e92_wok.Tv_app. change (Tv (a::b::v)*64+156=4*(Tv (a::b::v)*16+32)+28). lia. }
  rewrite E in T,S0,A. split; [|exact A]. split.
  - rewrite W,lin3e92_wok.Tv_app. change ((Tv (a::b::v)*16+32) mod 64=32).
    pose proof (N.div_mod (Tv (a::b::v)) 4 ltac:(lia)) as V.
    rewrite Tv_mod4 in V. symmetry. apply (N.mod_unique _ _ (Tv (a::b::v)/4)); lia.
  - split; [rewrite <-L,lowW_Tv by exact F; exact O|exact (conj T S0)].
Qed.

Lemma ordinary k : (3<=k)%nat ->
  let h:=hK k in let x:=Tv (omK k) in ready h x /\ B h<=4*x+28.
Proof.
  intros K h x. unfold x.
  pose proof (omK_ok k [pB;pD] eq_refl ltac:(cbn;lia) ltac:(lia)) as (l & s & Q & _).
  assert (O:okW (omK k)) by exact (proj1 (okS_ok _ _ _ Q)).
  pose proof (omK_len k) as L. pose proof (omK_NF k) as F.
  unfold omK in *; destruct (Nat.odd k).
  - destruct (word_ready pA pC [pD] (Nat.div2 k) h L F O ltac:(cbn;lia)) as [R V].
    exact (conj R (V eq_refl)).
  - destruct (word_ready pA pD [pA] (Nat.div2 k) h L F O ltac:(cbn;lia)) as [R V].
    exact (conj R (V eq_refl)).
Qed.

Theorem mwin_K k : (3<=k)%nat ->
  let P:=PK k in let h:=hK k in
  mwin true P (k+4) h (Z.to_N ((12*Z.of_nat P+16+4*clK k) mod 4^Z.of_nat (S (S h))))=true.
Proof.
  intros K P h. destruct (ordinary k K) as [R _]. pose proof (h_bd k K).
  pose proof (P_l k). unfold lK in H0. pose proof (LpN_lin (k-1)).
  unfold P,h,clK. rewrite (flip k (hK k) _ K ltac:(lia) R). apply read; [exact K|lia|lia|exact R].
Qed.
End lin3e493_word.

Module lin3e493_digits.
Import lin3k_phi lin3s7_blk lin3e9_inv lin3e92_wok lin3e35_wok lin3e493_head lin3e485_value lin3e493_slack lin3e93_sweep.
Local Open Scope Z_scope.
Lemma word_value ka j d q p m :
 prefix_ok j d q p -> (d+2*m=ka)%nat ->
 exists c,15*Z.of_N (Tv (digit p m))+c*mZ (ka+q)=
 320*p4 ka-32+Z.of_N (coeff j)*p4 (2*m+2).
Proof.
 intros (Q & L & _ & _ & _ & c & F) E. exists (Z.of_N c).
 pose proof (altT_Tv [pB;pD] m) as A.
 change (15*Tv (altT [pB;pD] m)+32*4^N.of_nat 2=15*32+32*4^N.of_nat (2*m+2))%N in A.
 unfold target in F.
 apply (f_equal Z.of_N) in A,F.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in A.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in F.
 change (15*Z.of_N (Tv (altT [pB;pD] m))+512=480+32*4^Z.of_nat (2*m+2)) in A.
 change (15*Z.of_N (Tv p)+32+Z.of_N c*4^Z.of_nat (S (length p))=
  Z.of_N (coeff j)+20*4^Z.of_nat d) in F.
 unfold digit,body. rewrite lin3e92_wok.Tv_app,N2Z.inj_add,N2Z.inj_mul,
   lin3e485_value.radix,altT_len. change (length [pB;pD]) with 2%nat.
 assert (V:mZ (ka+q)=4^Z.of_nat (S (length p))*4^Z.of_nat (2*m+2)).
 { unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (X:16*4^Z.of_nat ka=4^Z.of_nat d*4^Z.of_nat (2*m+2)).
 { change 16 with (4^2). rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 rewrite V,!p4_eq. pose proof (f_equal (fun a=>a*4^Z.of_nat (2*m+2)) F) as G.
 cbn beta in G. ring_simplify in G. ring_simplify. lia.
Qed.
End lin3e493_digits.
