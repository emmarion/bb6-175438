(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall e111_conv_to_int e15_to_e17_bval e17_to_e54_endl e35_to_e702_origin
 e37_to_e127_toti e51_to_e107_sweep e83_to_e105_model e89_to_e493_accept e89_to_e701_range e94_to_e134_era e9_to_e16_pi.
From L3 Require Import e131_to_f79_base e93_to_e191_boundary.
From L3 Require lin3e108_l1s lin3e134_pat lin3e131_frzt1 lin3e131_tgw.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xs6_rel.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep lin3e35_kap lin3e82_word.
Definition keep k X := if isV k then 256*X else 32*X.
(* Use the mean of 1/r and 1/K at every reserve, with K = 2^29.
   It asks for at most 1/r at entry (r <= K) and at least 1/(2K)
   thereafter. A new row releases exactly 1/(2r(r+1)) of the width. *)
Definition dn (r:Z) := 536870912 + r.
Definition nu (r:Z) := 1073741824*r.
Definition marginF r X k h q b s := fits s (k,h,q,b) /\ exists m,Mg s m /\ dn r*zl s<=nu r*(m-keep k X).
(* Nonnegative costs and positive range widths *)

Lemma keep_nn k X : 0<=X -> 0<=keep k X.
Proof. intro H. unfold keep. destruct (isV k);lia. Qed.
Lemma zl_pos s K : fits s K -> 2*p4 (qK K)<=zl s /\ 0<p4 (qK K).
Proof. intro F. rewrite (zl_fits _ _ F). split;[exact (zlK_ge K)|]. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma marginF_low r X k h q b s : r<=536870912 ->
 fits s (k,h,q,b) /\ (exists m,Mg s m /\ zl s<=r*(m-keep k X)) -> marginF r X k h q b s.
Proof.
 intros R (F & m & M & B). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (Z1 & Z2). unfold dn,nu. nia.
Qed.
Lemma cut_cap r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> z<=1073741824*M.
Proof.
 unfold dn,nu. intros R P H. assert (0<r*(1073741824*M-z)) by nia. nia.
Qed.
(* The head carries one high digit. Adding that digit to the signed
   value puts every endpoint in the same interval, at distance at
   least 2*4^q/4^15 from the reserved part. *)
Lemma margin_window r X k h q b s :
 1<=r -> 0<=X -> marginF r X k h q b s ->
 exists Hd I,s=(k,Hd,q,I) /\ length Hd=h /\ hok Hd=true /\
  -4*p4 q<I<4*p4 q /\ 2*p4 q<=1073741824*(I+hv Hd*p4 (S q)-keep k X).
Proof.
 intros R A (F & m & M & B). destruct (zl_pos _ _ F) as (L & P). cbn [qK] in L,P.
 pose proof (cut_cap r (zl s) _ R ltac:(lia) B) as Cap.
 pose proof (keep_nn k X A). assert (0<m) by lia.
 destruct s as [[[j Hd] w] I]. destruct F as (-> & Len & -> & _).
 exists Hd,I. split;[reflexivity|]. split;[exact Len|].
 destruct Hd as [|d [|a ds]];cbn [Mg hok hv] in *;[| |contradiction].
 - split;[reflexivity|]. lia.
 - destruct M as (D & M). split;[apply Nat.leb_le;exact D|]. rewrite p4S'.
   assert (0<=Z.of_nat d*(4*p4 q)<=4*p4 q) by nia. lia.
Qed.
(* Half of this distance pays four times the price at size q-16.
   The other half pays the linear cost of ending the register. *)
Lemma reserve_value X k q v : 0<=X -> (64<=q)%nat ->
 2*p4 q<=1073741824*(v-keep k X) ->
 32*X+4*p4 (q-16)+12*Z.of_nat q+12<=v.
Proof.
 intros A Q H. pose proof (BQ_UU q Q) as B. change UU with 4294967296 in B.
 pose proof (BQ_ge q).
 assert (E:p4 q=4294967296*p4 (q-16)).
 { rewrite !p4_eq. change 4294967296 with (4^16). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 unfold keep in H. destruct (isV k);lia.
Qed.
(* one step at the same reserve: the form every law `margin r .. s -> exists d, .. /\ margin r .. d` ends with *)
Lemma lin a b r z z' M M' : 1<=r -> 0<a -> 0<=b -> a*z'=b*z -> b*M<=a*M' -> dn r*z<=nu r*M -> dn r*z'<=nu r*M'.
Proof.
 intros R A B E L H. assert (N:0<=nu r) by (unfold nu;lia). apply (Z.mul_le_mono_pos_l _ _ a A).
 replace (a*(dn r*z')) with (b*(dn r*z)) by (replace (a*(dn r*z')) with (dn r*(a*z')) by ring;rewrite E;ring).
 refine (Z.le_trans _ (b*(nu r*M)) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (b*(nu r*M)) with (nu r*(b*M)) by ring. replace (a*(nu r*M')) with (nu r*(a*M')) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma marginF_mono r r' X k h q b s : 1<=r<=r' -> marginF r X k h q b s -> marginF r' X k h q b s.
Proof.
 intros [R L] (F & m & M & B). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (Z1 & Z2).
 pose proof (cut_cap r (zl s) _ R ltac:(lia) B) as Cap.
 pose proof (Z.mul_le_mono_nonneg_r r r' (1073741824*(m-keep k X)-zl s) ltac:(lia) L).
 unfold dn,nu in *. nia.
Qed.
(* the change of row, any reserve *)
(* One unit of room quadruples the budget. The product r(r+1)
   grows by a factor of at most three. *)
Lemma room_product (n:nat) :
 (536870912+Z.of_nat n)*(536870913+Z.of_nat n)*256<=4^(34+Z.of_nat n).
Proof.
 induction n as [|n IH].
 - change (536870912*536870913*256<=295147905179352825856). lia.
 - rewrite Nat2Z.inj_succ, (Z.add_succ_r 34), Z.pow_succ_r by lia. nia.
Qed.
Lemma room_value r a q : 1<=r -> (a+34+Z.to_nat (r-536870912)<=q)%nat ->
 r*(r+1)*(256*p4 a)<=p4 q.
Proof.
 intros R L. set (n:=Z.to_nat (r-536870912)) in *.
 assert (U:r*(r+1)<=(536870912+Z.of_nat n)*(536870913+Z.of_nat n))
   by (apply Z.mul_le_mono_nonneg;unfold n;lia).
 pose proof (room_product n) as B. rewrite !p4_eq.
 replace (r*(r+1)*(256*4^Z.of_nat a)) with (4^Z.of_nat a*(r*(r+1)*256)) by ring.
 apply (Z.le_trans _ (4^Z.of_nat a*4^(34+Z.of_nat n))).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg|];lia.
 - rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma margin_change r z m u v : 1<=r -> 0<=u -> 0<=z ->
 2*r*(r+1)*v<=z ->
 dn r*z<=nu r*(m-u) -> dn (r+1)*z<=nu (r+1)*(m-v).
Proof.
 intros R U Z0 H F. unfold dn,nu in *.
 apply (Z.mul_le_mono_pos_l _ _ r ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (r+1) ltac:(lia) F).
 assert (0<=r*(r+1)*u) by (apply Z.mul_nonneg_nonneg;nia).
 nia.
Qed.
Lemma boundsF r X k h q b s : 1<=r -> 64<=X -> (64<=q)%nat \/ BQ q<=X -> marginF r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ dn r*zl s<=nu r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B].
 destruct (zl_pos _ _ F) as (L & P). cbn [qK] in L,P.
 pose proof (cut_cap r (zl s) _ R ltac:(lia) B) as Cap. destruct Q as [Q|Q].
 - pose proof (BQ_UU q Q) as V. change UU with 4294967296 in V.
   pose proof (keep_nn k X ltac:(lia)). lia.
 - unfold keep in Cap. destruct (isV k);lia.
Qed.
(* closing tactic of a step at the same reserve: the length law T and the old margin D give the new one *)
Ltac resx a b :=
 match goal with D:dn ?r*?z<=nu ?r*?M |- dn ?r*?z'<=nu ?r*?M' => refine (lin a b r z z' M M' _ _ _ _ _ D);[lia|lia|lia|lia|first [lia|Z.to_euclidean_division_equations;lia]] end.
Ltac resc := first [resx 1 1|resx 1 2|resx 1 4|resx 1 8|resx 2 1|resx 1 16|resx 1 32|resx 1 64|resx 1 128].
Lemma marker_marginF r X z t m g : 1<=r -> 64<=X -> g<=64*X -> 2*t=8*z -> dn r*z<=nu r*(m-32*X) -> dn r*t<=nu r*(4*m-g-28-32*X).
Proof. intros R A G E B. refine (lin 2 8 r z t _ _ R _ _ E _ B);lia. Qed.
Lemma end_marginF r X z t m g c u : 1<=r -> 64<=X -> g<=64*X -> u<=256*X -> 32<=c -> 2*t=2*c*z -> dn r*z<=nu r*(m-32*X) -> dn r*t<=nu r*(c*m-g-256-u).
Proof. intros R A G U C E B. refine (lin 1 c r z t _ _ R _ _ _ _ B);nia. Qed.
(* Each extra cell above 34 pays for an increment of r beyond K. *)
Definition liftR (r Y:Z) (w:nat) : Prop := exists a,Y=p4 a /\ (a+34+Z.to_nat (r-536870912)<=w)%nat.
Theorem liftF_R r X Y k h q b s : 1<=r -> 0<=X -> 0<=Y -> liftR r Y q -> marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof.
 intros R X0 Y0 L (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (Z1 & Z2). cbn [qK] in Z1,Z2.
 assert (U:r*(r+1)*keep k Y<=r*(r+1)*(256*Y))
   by (apply Z.mul_le_mono_nonneg_l;[nia|unfold keep;destruct (isV k);lia]).
 refine (margin_change r (zl s) m _ _ R (keep_nn k X X0) ltac:(lia) _ H).
 destruct L as (a & -> & A). pose proof (room_value r a q R A). lia.
Qed.
Lemma liftR_ok r a w : (a+34+Z.to_nat (r-536870912)<=w)%nat -> liftR r (p4 a) w.
Proof. intro H. exists a. split;[reflexivity|exact H]. Qed.
End lin3xs6_rel.

Module lin3e714_reserve.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep.
Notation keep := lin3xs6_rel.keep.
Definition margin r X k h q b s := lin3xs6_rel.marginF r X k h q b s.
(* The very first fold already has the reserve used by its route. *)
Lemma fold_start X q b s :
 fitsT s ((K1,0%nat,q,b),1000000000) -> p4 q=256*X -> 0<=X ->
 margin 8 X K1 0 q b s.
Proof.
 intros (F & m & H & D) E P. apply lin3xs6_rel.marginF_low;[lia|].
 split;[exact F|]. exists m. split;[exact H|].
 rewrite (zl_fits _ _ F) in D |- *. unfold UU in D. change (2^32) with 4294967296 in D.
 change (1000000000*(2*p4 q)<=4294967296*m) in D.
 change (2*p4 q<=8*(m-32*X)). lia.
Qed.
Lemma lift_reserve r X Y k h q b s :
 1<=r -> 0<=X -> 0<=Y ->
 lin3xs6_rel.liftR r Y q ->
 margin r X k h q b s -> margin (r+1) Y k h q b s.
Proof. exact (lin3xs6_rel.liftF_R r X Y k h q b s). Qed.
(* a margin opened: the register, its value m and the two bounds; `shut` closes the margin of the next register from its value law H *)
Local Open Scope nat_scope.
Local Opaque BQ.
Lemma open_any r X k h q b s : (1<=r)%Z -> (64<=X)%Z -> 64<=q \/ (BQ q<=X)%Z -> margin r X k h q b s ->
 exists Hd I m,s=(k,Hd,q,I) /\ length Hd=h /\ bokP b (bres I) /\ fits (k,Hd,q,I) (k,h,q,b) /\ Mg (k,Hd,q,I) m /\ (BQ q<=m)%Z /\ (lin3xs6_rel.dn r*zl (k,Hd,q,I)<=lin3xs6_rel.nu r*(m-keep k X))%Z.
Proof.
 intros R A Q F. destruct (lin3xs6_rel.boundsF r X k h q b s R A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & L & -> & H).
 exists Hd,I,m. repeat (split;[first [reflexivity|assumption]|]). exact D.
Qed.
Ltac shut H := eexists;split;[exact H|];unfold keep,endM,endR,mkM,mkR in *;cbn [isV] in *;lin3xs6_rel.resc.
End lin3e714_reserve.

Module lin3e134_end.
Import lin3e35_kap lin3e9_unit lin3e83_law lin3e35_wok lin3e92_crossz Znumtheory Zpow_facts lin3e17_law lin3e37_lean lin3e92_inv lin3e108_l1s
 lin3e108_l1b lin3e134_tok lin3e134_era lin3e134_pat.
Local Open Scope Z_scope.
Section H.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Notation p := (pK ka).
(* An entry consists of the two consecutive prices bracketing the
   crossing, its full or lean head, and a valid tail. Its room in the
   receiving register can be checked separately. *)
Definition head_info i m o ms : Prop :=
  let t := tokJ ka (i + 2) (m + 3) in
  (1 <= m)%nat /\ t < capK ka <= tokJ ka (i + 2) (m + 2) /\ trlOK ka (i + 2) (m + 1) (L6K ka) ms /\
  (o = None /\ t <= 14 \/
   exists K, o = Some K /\ (1 <= K < PK ka)%nat /\ (lin3e35_wok.hK ka <= K)%nat /\ 2 * 4 ^ Z.of_nat (S K) + 27 <= t <= 3 * (lin3e108_end.UKg K - Z.of_N (RloN K)) + 14).
Lemma read_head i m o ms : (1 <= m)%nat -> expOK i (m+2) ->
  5 * Y (i+2) (m+2) < A -> A <= 5 * Y (i+2) (m+3) ->
  o = vdT ka (i+2) (m+3) -> trlOK ka (i+2) (m+1) (L6K ka) ms ->
  head_info i m o ms.
Proof.
  intros H1 He B2 B3 EV Htl. unfold head_info. cbv zeta.
  set (t := tokJ ka (i+2) (m+3)).
  unfold expOK in He.
  assert (X2 : 0 <= expZ (i + 2) (m + 2)) by (unfold expZ; lia).
  assert (X3 : 0 <= expZ (i + 2) (m + 3)) by (unfold expZ; lia).
  pose proof (proj2 (cross_Y ka Hk (i + 2) (m + 2) ltac:(lia) X2) B2) as Hcap.
  assert (Hlt : t < capK ka) by (pose proof (proj1 (cross_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3)) as Q; fold t in Q; lia).
  split; [exact H1|]. split; [exact (conj Hlt Hcap)|]. split; [exact Htl|]. rewrite EV.
  unfold vdT, fullB. destruct (Z.leb_spec (4 * A) (15 * Y (i + 2) (m + 3))) as [F|NF].
  - left. split; [reflexivity|]. apply (full_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3). exact F.
  - right. destruct (lean_Y ka Hk (i + 2) (m + 3) ltac:(clear - H1;lia) X3 B3 NF) as (W1 & W2 & K1 & K2).
    set (K := Klean ka (i + 2) (m + 3)) in *. exists K. fold t in W1, W2.
    pose proof (p_big ka Hk) as Hp. pose proof (pK_big ka ltac:(lia)) as Hpk.
    assert (HK1 : (1 <= K)%nat) by (clear - H1 Hp K K1 K2;lia). pose proof (UKg_lo K HK1) as HU.
    split; [reflexivity|]. split; [split; [exact HK1|unfold PK, pK in *; lia]|].
    split; [unfold lin3e35_wok.hK; destruct (Nat.odd ka); (clear - H1 HK1 Hp Hpk K K1;lia)|]. split; [exact W1|unfold RloN; clear - W2 HU; lia].
Qed.
Lemma head_ok i n Gx m o tl :
  head_info i m o tl -> (m < n)%nat -> expOK i (n+1) -> (L6K ka <= Gx)%N ->
  ((S m < n)%nat \/ match o with
    | None => True
    | Some K => Z.of_nat K + 2 <= 2*p+2 \/
                4*((tokJ ka (i+2) (m+3)-14)/3)+12 <= Z.of_N Gx
    end) ->
  trlOK ka i n Gx ((m,o)::tl).
Proof.
  intros (Hm & (Low & Hcap) & Htl & [(-> & F)|(K & -> & (HK1 & HK) & Hh & W1 & W2)]) B He HG HR.
  - cbn [trlOK]. split; [lia|]. split; [exact Hcap|]. split; [exact F|exact Htl].
  - cbn [trlOK]. split; [lia|]. split; [lia|]. split; [exact Hh|]. split; [lia|].
    split; [exact Hcap|]. split; [exact W1|]. split; [exact W2|]. split; [|exact Htl].
    assert (B1 : (1 <= m < n)%nat) by lia. pose proof He as He'. unfold expOK in He'.
    assert (X3 : 0 <= expZ (i+2) (m+3)) by (unfold expZ; lia).
    assert (B3 : A <= 5 * Y (i+2) (m+3)).
    { pose proof (proj2 (cross_Y ka Hk (i+2) (m+3) ltac:(lia) X3)). lia. }
    assert (Hd0 : 0 <= (tokJ ka (i + 2) (m + 3) - 14) / 3) by (apply Z.div_pos; lia).
    destruct (Nat.ltb_spec (S m) n) as [Hlt|Hge].
    + destruct (lean_tok ka Hk i n m Gx ltac:(lia) Hlt He) as [E1 E2]. rewrite E1.
      assert (X4 : 0 <= expZ (i + 2) (m + 4)) by (unfold expZ; (clear - B1 HK1 He' Hlt K; lia)).
      pose proof (Yq_j1 ka Hk (i + 2) (m + 3) ltac:(clear - B1;lia) ltac:(unfold expZ in *; (clear - B1 HK1 Hlt K X4;lia))) as EJ. replace (S (m + 3)) with (m + 4)%nat in EJ by (clear;lia).
      assert (F4 : tokJ ka (i + 2) (m + 4) <= 14) by (apply (full_Y ka Hk (i + 2) (m + 4) ltac:(clear - B1;lia) X4); (clear - B1 B3 EJ HK1 Hlt K;lia)).
      assert (0 <= (14 - tokJ ka (i + 2) (m + 4)) / 3) by (apply Z.div_pos; (clear - F4;lia)).
      rewrite Z2N.id by lia. lia.
    + assert (En : S m = n) by lia.
      rewrite En, lean_last by exact Hk.
      destruct HR as [L|[HK2|Room]]; [lia| |exact Room].
      rewrite (lin3e108_end.UKg_gen K HK1) in W2. unfold RloN in W2.
      pose proof (lin3e17_law.LpN_Z K) as EL. pose proof (lin3e17_law.LpN_Z (PK ka)) as ELP.
      rewrite lin3e0_fastphi.LpF_eq in HG.
      assert (EPK : Z.of_nat (S (PK ka)) = Z.of_nat (S K) + (2 * p + 2 - Z.of_nat K)) by (unfold PK, pK; lia).
      rewrite EPK, Z.pow_add_r in ELP by (first [clear - HK1 HK2 K; lia | clear - HK1 K; lia | clear - HK2 K; lia | lia]).
      assert (M : 16 <= 4 ^ (2 * p + 2 - Z.of_nat K)) by (change 16 with (4 ^ 2); apply Z.pow_le_mono_r; lia).
      set (w := 4 ^ Z.of_nat (S K)) in *. set (W := 4 ^ (2 * p + 2 - Z.of_nat K)) in *.
      assert (Hw : 1 <= w) by (unfold w; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S K)) ltac:(clear;lia) ltac:(clear - HK1 K;lia)); (clear - H K;lia)).
      assert (MW : 16 * w <= w * W) by (clear - M;nia).
      lia.
Qed.
End H.
End lin3e134_end.

Module lin3e134_fast.
Import lin3e83_law Znumtheory Zpow_facts lin3e134_tok lin3e134_pat lin3e134_end.
Local Open Scope Z_scope.
Definition vSW (c PKz x W' : Z) : option nat :=
  if p2 (x + 2) <=? 22185 * c * W' then None
  else Some (Z.to_nat (PKz - (x - Elean (p2 (x + 2) - 22185 * c * W') + 1) / 2)).
Definition roomb (PKz : Z) (n m : nat) (o : option nat) : bool :=
  (S m <? n)%nat || match o with None => true | Some K => Z.of_nat K + 2 <=? PKz end.
Fixpoint upF (c x' : Z) (fuel a : nat) (W : Z) : nat * Z :=
  match fuel with
  | O => (a, W)
  | S f => if 7395 * c * (1021 * W) <? p2 (x' + 8 * Z.of_nat (S a)) then upF c x' f (S a) (1021 * W) else (a, W)
  end.
End lin3e134_fast.

Module lin3e134_inst.
Import lin3e83_law Znumtheory Zpow_facts lin3e37_lean lin3e92_inv lin3e108_l1s lin3e134_tok lin3e134_end lin3e134_fast.
Local Open Scope Z_scope.
Theorem gap_m4a ka i j : (2 <= j)%nat -> 0 <= expZ i j -> (tokJ ka i j - 2) mod 4 = 1.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_m12 ka i j Hj ltac:(unfold expZ in He; lia)) as H.
  pose proof (Z.div_mod (tokJ ka i j) 12 ltac:(lia)) as D. rewrite H in D.
  replace (tokJ ka i j - 2) with (1 + (3 * (tokJ ka i j / 12) + 2) * 4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma shift_m4 X d : (X - 4 * d - 12) mod 4 = X mod 4.
Proof. replace (X - 4 * d - 12) with (X + (- d - 3) * 4) by ring. apply Z.mod_add. lia. Qed.
Theorem gap_m4b ka i j : (2 <= j)%nat -> 0 <= expZ i j -> ((14 - tokJ ka i j) / 3) mod 4 = 1.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_m12 ka i j Hj ltac:(unfold expZ in He; lia)) as H.
  pose proof (Z.div_mod (tokJ ka i j) 12 ltac:(lia)) as D. rewrite H in D.
  replace (14 - tokJ ka i j) with ((1 + (- (tokJ ka i j / 12)) * 4) * 3) by lia. rewrite Z.div_mul by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3e134_inst.

Module lin3e714_step.
(* One step of a register with its margin, for every reserve r >= 1: into a marker, into an end, from KV into a marker. *)
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque BQ vmk vend.
Theorem marker_any r X k h q b s g : (1<=r)%Z -> (64<=X)%Z -> 64<=q -> k<>KV -> margin r X k h q b s -> (mkGc k b q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X k h (S q) (rN g) d.
Proof.
 intros R A Q K F L U. destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F) as (Hd & I & m & -> & _ & J & Fi & M & B & D).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B (Z.le_trans _ _ _ (mkGc_ok k b _ q J) L)) as (d & E & H & Z0). exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact Fi|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|]. unfold mkR,mkM,keep in *. destruct k;[| |contradiction];cbn [isV] in *;exact (lin3xs6_rel.marker_marginF _ _ _ _ _ _ R A U Z0 D).
Qed.
Theorem end_any r X k h q s o g K' : (1<=r)%Z -> (64<=X)%Z -> 64<=q -> k<>KV -> margin r X k h q 2 s -> (BQ q<=Z.of_N g<=64*X)%Z ->
 kend (k,h,q,2) o (rN g)=Some K' -> exists d,vend s o g=Some d /\ let '(k',h',q',b'):=K' in margin r X k' h' q' b' d.
Proof.
 intros R A Q K F [L U] T. destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F) as (Hd & I & m & -> & _ & J & Fi & M & B & D).
 destruct (vend_mg k Hd q I o g m ltac:(lia) M B L (kend_law _ _ _ _ _ _ _ _ T J)) as (d & E & H & Z0). exists d. split;[exact E|].
 destruct K' as [[[k' h'] q'] b']. split;[eapply vend_sk;[exact E|exact Fi|exact T]|]. eexists. split;[exact H|].
 assert (T1:(keep k' X<=256*X)%Z) by (unfold keep;destruct (isV k');lia). unfold endM,endR in *. unfold keep in D.
 destruct k;[| |contradiction];destruct o;cbn [isV] in *;first [exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 64 _ R A U T1 ltac:(lia) Z0 D)|exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 32 _ R A U T1 ltac:(lia) Z0 D)|injection T as <- _ _ _;unfold keep in *;cbn [isV] in *;lin3xs6_rel.resc].
Qed.
(* a register on KV turns to KE *)
Theorem turn_any r X h q b s g : (1<=r)%Z -> (64<=X)%Z -> 2<=q -> 64<=q \/ (BQ q<=X)%Z -> b=2 \/ b=3 -> margin r X KV h q b s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g+17<=224*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R A Q2 Q Bb F L U. destruct (open_any _ _ _ _ _ _ _ R A Q F) as (Hd & I & m & -> & _ & J & Fi & M & B & D).
 assert (Y:bres I=b) by (unfold bokP in J;lia).
 destruct (vmk_mgR KV Hd q I g m Q2 M B ltac:(rewrite Y;destruct Bb;subst b;exact L)) as (d & E & H & Z0). exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact Fi|]. destruct Bb;subst b;reflexivity.
 - rewrite Y in H,Z0. destruct Bb;subst b;cbn [mkM mkR isV Nat.eqb] in Z0,H;shut H.
Qed.
Definition bank_marker r X k h q b s g (R:(1<=r)%Z) (_:(BQ q<=X)%Z) := marker_any r X k h q b s g R.
Theorem bank_end r X k h q s g k' h' q' :
 (1<=r)%Z -> (BQ q<=X)%Z -> (64<=X)%Z -> 64<=q -> k<>KV -> margin r X k h q 2 s ->
 (BQ q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z ->
 kend (k,h,q,2) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ margin r X k' h' q' (rN g) d.
Proof. intros R _ A Q K F L U E. exact (end_any r X k h q s true g _ R A Q K F (conj L U) E). Qed.
Lemma end_KE r X h q s g : (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 h (q+2) (rN g) a.
Proof. intros R A Q U F. rewrite (Nat.add_comm q). exact (end_any r X KE h q s false g _ R A Q ltac:(discriminate) F U eq_refl). Qed.
Lemma end_K1 r X h q s g : (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof. intros R A Q U F. rewrite (Nat.add_comm q). exact (end_any r X K1 h q s false g _ R A Q ltac:(discriminate) F U eq_refl). Qed.
Definition rejoin_any r X h q s g (R:(1<=r)%Z) A B Q := turn_any r X h q 3 s g R A Q (or_intror B) (or_intror eq_refl).
End lin3e714_step.

Module lin3e734_hold.
Import lin3e51_wakef lin3e105_skel lin3e111_marg lin3e714_reserve lin3e93_sweep
  lin3e17_val lin3e107_cfold lin3e131_frzt1 lin3e131_tgw lin3f79_base.
Local Open Scope nat_scope.
Local Opaque BQ.
Theorem contact_margin r X t h q b s N c :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> margin r X (sourceK t) h q b s ->
 (BQ q<=Z.of_nat N)%Z ->
 (Z.of_nat N+(if isV (sourceK t) then 0 else 40)<=(if isV (sourceK t) then 64 else 32)*X)%Z ->
 contactResidue t b c (Z.of_nat N) ->
 exists a, prepared t b N s a /\ margin r X (nextK t) (nextH t h) (nextQ t h q) c a.
Proof.
 intros R A Q F L U C.
 destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F) as (Hd & I & m & -> & <- & J & _ & M & B & D).
 exists (reaction t Hd q I (Z.of_nat N)). split.
 - exists Hd,q,I,m. repeat (split;[first [reflexivity|lia|exact J|exact M|exact (proj1 (C I J))]|]). exact L.
 - split.
   + refine (reaction_fit t Hd q I b c _ ltac:(lia) C J _).
     destruct Hd as [|d [|d' Hd]]; cbn [length Mg] in *; [lia|lia|contradiction].
   + destruct (reaction_mg t Hd q I m (Z.of_nat N) ltac:(lia) M B ltac:(lia)) as [H Z0].
     destruct t; cbn [nextK sourceK isV contactMargin contactScale] in *; shut H.
Qed.
Theorem frozen_any r X t h q b p s g n :
 let u:=train_size t p in let z:=Z.of_N (6*lin3b1_jump.LpN u) in
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> margin r X (sourceK t) h q b s ->
 (BQ q<=z)%Z ->
 (z+(if isV (sourceK t) then 0 else 40)<=(if isV (sourceK t) then 64 else 32)*X)%Z ->
 charge p u n g -> (forall d,bokP b d -> accepts t d) ->
 exists a, frozen_contact s p u g n a /\ margin r X (nextK t) (nextH t h) (nextQ t h q) (nextB t) a.
Proof.
 intros u z R A Q F L U G C.
 pose proof (ordinary_residue t b u C) as V. unfold z in *. rewrite room_Z in L,U,V.
 destruct (contact_margin r X t h q b s _ _ R A Q F L U V) as (a & E & M).
 exists a. exact (conj (frozen_first _ _ _ _ _ _ _ G E) M).
Qed.
Definition reads_word s p g a :=
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Definition Bword p g (r:side) := fzB (2*p+3) ([S0]^^(N.to_nat g) *> r).
Definition BRead s p g a := StepOKL s (Bword p g) (length (fzBL (2*p+3) (N.to_nat g))) a.
Lemma finish_contact s p u g n a d y :
 frozen_contact s p u g n a ->
 vtrain a (dtsN u)=Some d -> vend d false (g-n)=Some y -> reads_word s p g y.
Proof.
 intros F V E. exact (first_join _ _ _ _ _ _ _ F (fbL_okL _ _ _ _ _ V E)).
Qed.
End lin3e734_hold.

Module lin3e478_ratio.
Import lin3e83_law lin3e134_fast.
Definition price c a := 7395*c*1021^Z.of_nat a.
Definition limit x a := 2^(x+8*Z.of_nat a).
Definition bracket c x a :=
 0<=x /\ price c a<limit x a /\ 256*limit x a<=1021*price c a.
Lemma lift_price c a i : price c (a+i)=1021^Z.of_nat i*price c a.
Proof.
 unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
Lemma lift_limit x a i : 0<=x ->
 limit x (a+i)=256^Z.of_nat i*limit x a.
Proof.
 intro H. unfold limit. rewrite Nat2Z.inj_add.
 replace (x+8*(Z.of_nat a+Z.of_nat i)) with (x+8*Z.of_nat a+8*Z.of_nat i) by ring.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity.
Qed.
Lemma tick_limit x a : 0<=x -> limit (x+8) a=256*limit x a.
Proof.
 intro H. unfold limit.
 replace (x+8+8*Z.of_nat a) with (8+(x+8*Z.of_nat a)) by ring.
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Definition stride c x a :=
 if 1021^5*price c a <? 256^6*limit x a then 5%nat else 4%nat.
Theorem next_bracket c x a :
 bracket c x a -> bracket c (x+8) (a+stride c x a).
Proof.
 intros (X & A & B).
 unfold bracket. rewrite tick_limit,lift_limit,lift_price by lia.
 unfold stride. destruct (1021^5*price c a <? 256^6*limit x a) eqn:E.
 - apply Z.ltb_lt in E.
   change (1021^Z.of_nat 5) with (1021^5). change (256^Z.of_nat 5) with (256^5). lia.
 - apply Z.ltb_ge in E.
   change (1021^Z.of_nat 4) with (1021^4). change (256^Z.of_nat 4) with (256^4). lia.
Qed.
Lemma prior_price c x a : 0<=x ->
 price c (S a)<limit x (S a) -> price c a<limit x a.
Proof.
 intro X. replace (S a) with (a+1)%nat by lia.
 rewrite lift_limit,lift_price by lia.
 change (1021^Z.of_nat 1) with 1021. change (256^Z.of_nat 1) with 256.
 assert (L:0<limit x a) by (unfold limit;apply Z.pow_pos_nonneg;lia). lia.
Qed.
Lemma below_price c x a j : 0<=x -> (a<=j)%nat ->
 price c j<limit x j -> price c a<limit x a.
Proof.
 intros X H. induction H;intro B;[exact B|exact (IHle (prior_price _ _ _ X B))].
Qed.
Lemma up_test c x a : 0<=x ->
 (7395*c*(1021*1021^Z.of_nat a) <? p2 (x+8*Z.of_nat (S a))) =
 (price c (S a) <? limit x (S a)).
Proof.
 intro H. rewrite p2_pow. unfold limit,price. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 reflexivity.
Qed.
Theorem choose c x j : bracket c x j ->
 forall f a, (a<=j<a+f)%nat ->
 upF c x f a (1021^Z.of_nat a)=(j,1021^Z.of_nat j).
Proof.
 intros (X & H & B) f. induction f as [|f IH];intros a A;[lia|].
 cbn [upF]. rewrite up_test by lia.
 destruct (Nat.eq_dec a j) as [->|D].
 - assert (E:(price c (S j) <? limit x (S j))=false) by (apply Z.ltb_ge;replace (S j) with (j+1)%nat by lia;
     rewrite lift_price,lift_limit by lia;
     change (1021^Z.of_nat 1) with 1021;change (256^Z.of_nat 1) with 256;lia).
   rewrite E. reflexivity.
 - assert (E:(price c (S a) <? limit x (S a))=true) by
    (apply Z.ltb_lt;exact (below_price c x (S a) j X ltac:(lia) H)).
   rewrite E. rewrite <-Z.pow_succ_r,<-Nat2Z.inj_succ by lia. apply IH. lia.
Qed.
End lin3e478_ratio.

Module lin3i06_rear.
Import Individual62 lin3e714_reserve.
Local Open Scope nat_scope.
Lemma margin_mono r r' X j h q b s :
 (1<=r<=r')%Z -> (0<=X)%Z -> margin r X j h q b s -> margin r' X j h q b s.
Proof. intros R _. exact (lin3xs6_rel.marginF_mono r r' X j h q b s R). Qed.
End lin3i06_rear.
