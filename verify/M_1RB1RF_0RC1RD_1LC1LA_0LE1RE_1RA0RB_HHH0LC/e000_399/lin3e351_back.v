From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e244_cap lin3e245_fire lin3e246_stop lin3e249_fall lin3e249_room lin3e247_train lin3e247_paid lin3e213_contact lin3e38_up lin3e249_guard lin3e247_value lin3e190_merge lin3e245_test lin3e245_guard lin3e245_window lin3e250_both lin3e246_short lin3e239_band lin3e275_mass lin3e233_middle lin3e233_train lin3e275_amount lin3e250_token lin3e230_cost lin3e245_last lin3e243_range lin3e244_five lin3e351_fee lin3e351_track lin3e351_mass lin3e243_place lin3e243_affine lin3e351_both lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition returning y b f v dst l (s m G:N) :=
 exists a, (2<=a)%N /\ (p4 (v+f)<=Z.of_N (a-2))%Z /\
 (Z.of_N a<=64*p4 (v+f))%Z /\
 (Z.of_N a mod 4=(Z.of_nat y+Z.of_nat b+1) mod 4)%Z /\
 dst=overflow5 l (final5 (v+f)) a.
Lemma return_track n N k i t m l r a w b v c h w' :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 row_res ka -> 6<=h -> series3 ka r h -> lifts3 ka w' ->
 (p4 (odd4 n)<=Z.of_nat a<=10*p4 (odd4 n))%Z ->
 scales5 (size5 q p) v -> (Z.of_nat b<=p4 (z3 q p))%Z ->
 FourthState ka N k i t m l r a w (tracked5 q p b v c) ->
 FourthState ka N k i t m l r a w (returning a b (size5 q p) v c).
Proof.
 intros ka q p Res H F0 W0 (Y0 & Y1) K U
   (rs & y & Len & Ne & Ready & Sync & Test & g & gf & u & x & Bs & rho & z &
    s & inc & gh & hf & Bs' & rho' & z' & s' & inc' & E & J & L & T & M & Y &
    D & Z0 & L' & T' & M' & Y' & Hit & Mid & W & Z & j & X & RX & R & A & Total & F &
    a' & B & Eq & Out).
 assert (Band:within5 (size5 q p)
    (value (size5 q p) (debt5 q p (atOdd q s' (Z.to_N (thirdGap (front3 ka) hf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b (proj2 (train_scale4 n)) Mid U). }
 pose proof (token5_large _ _ _ _ _ K Band Eq) as Price.
 assert (K0:3<=ka) by (unfold ka,level;lia).
 set (b0:=shift3 ka 1 r).
 pose proof (F0 1 ltac:(lia)) as B0. fold b0 in B0.
 pose proof (proj2 (initial_front n b0 a 0%N Y0 B0)) as S0a.
 destruct (seed3 ka r h a ltac:(lia) F0 S0a) as (_ & _ & Al).
 pose proof (proj2 (short_guards n r h 2 b0 a H F0 B0 Y1 Al)) as Short.
 pose proof (proj1 (front_guards n r h 2 b0 a w' H F0 W0 (proj1 (allows_range _ _ B0)) Y0 Al)) as Pass.
 set (st:=both3 ka r a) in *.
 change (short4 ka st) in Short. change (passes3 ka w' (shift3 ka 4 r) st) in Pass.
 destruct (both_aligned n r h a H F0 Y0) as (Align & Len0).
 fold ka st in Align,Len0.
 pose proof (series_cap ka r h 4 (rsOf st) F0 ltac:(lia)) as Cap.
 pose proof (proj2 (proj2 (proj1 (front_last ka _ st K0 Align Cap)))) as Bound.
 unfold short4 in Short. unfold passes3 in Pass. rewrite Z0 in Pass,Short.
 destruct Pass as (Pass & _). rewrite <-Z0 in Pass.
 change (2*thirdGap (front3 ka) hf<p4 q)%Z in Short.
 assert (G:(Z.of_N (Z.to_N (thirdGap (front3 ka) hf))<=p4 q)%Z)
   by (clear - Short Y';fold ka in Y';lia).
 pose proof (front_mass ka _ _ _ _ _ _ _ K0 Bound Pass (proj1 M') G) as Mass.
 fold q in Mass.
   match type of A with context [cellsFN ?f ?j] =>
   pose proof (short_amount q p _ b _ X _ (cellsFN f j) (proj2 (train_scale4 n)) Mass
   (proj1 (proj2 (proj2 Hit))) RX U) as Amount end.
 rewrite <- A in Amount. rewrite <- (Nat.add_assoc _ (N.to_nat Z) (b-paid4 p)) in Amount.
 pose proof (token5_upper _ _ _ _ _ K Band Amount Eq) as Upper.
 pose proof (both_mass n r h a _ _ _ _ _ _ H F0 Res Y0 Z0 M' Y') as MassMod.
 fold ka q in MassMod.
 pose proof (object_mod p b) as Obj.
 pose proof (token_mod (size5 q p) v (debt5 q p (atOdd q s' (Z.to_N (thirdGap (front3 ka) hf))) b)
    (full KE [] W j (N.to_nat Z+(b-paid4 p)))) as Token.
 rewrite <- Eq,Total in Token.
 assert (Residue:(Z.of_N a' mod 4=(Z.of_nat a+Z.of_nat b+1) mod 4)%Z).
 { clear - Token MassMod Obj. rewrite Nat2Z.inj_add in Token. lia. }
 exists rs,y. split;[exact Len|]. split;[exact Ne|]. split;[exact Ready|].
 split;[exact Sync|]. split;[exact Test|].
 exists g. exists gf. exists u. exists x. exists Bs. exists rho. exists z. exists s. exists inc. exists gh. exists hf. exists Bs'. exists rho'. exists z'. exists s'. exists inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[exact Z0|].
 split;[exact L'|]. split;[exact T'|]. split;[exact M'|]. split;[exact Y'|].
 exists a'. exact (conj B (conj Price (conj Upper (conj Residue Out)))).
Qed.
