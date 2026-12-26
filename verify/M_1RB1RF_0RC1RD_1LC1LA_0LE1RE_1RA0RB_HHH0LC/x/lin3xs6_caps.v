(* lin3xs6_caps: WHERE THE CONSTANT CAPS OF THE CHECKERS OF 2026-12-25 BITE (stage lin3xs6).  Written by work/lin3xs6/mkcaps.py.  Proves no level.
   regular and child: every branch of lin3exr_cond.allR8 holds a sizeT with z+16 <= 10^6; line: every branch of lin3xm9_wide.allL4 holds level <= 1072000000. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xh0_reg lin3xh0_line lin3ex6u_base lin3exr_cond lin3xe5_level lin3w48_c_y01h_level lin3xr3_reg lin3xd8_reg lin3xm9_wide lin3ex1_levels lin3xg2_level lin3ex1_branch lin3ex4_all lin3ex4_kid lin3ex4_reg lin3ex4_wide lin3ex6u_level lin3exe_occ lin3exe_one lin3exe_zero lin3exeb_level lin3exeb_short lin3exr_cond lin3x54_level lin3x65_level lin3x92_level lin3xd7_reg lin3xd8_reg lin3xd9_reg lin3xe0_reg lin3xe2_reg lin3xe4_kid lin3xe6_reg lin3xe9_reg lin3xf1_reg lin3xf3_level lin3xf3_olevel lin3xf3_qlevel lin3xf4_level lin3xf5_kid lin3xf5_reg lin3xg0_reg lin3xg2_branch lin3xg2_dates lin3xg2_level lin3xg2_wide lin3xg3_level lin3xh0_line lin3xh0_reg lin3xh1_reg lin3xh4_wide lin3xi2_reg lin3xi3_level lin3xi9_reg lin3xj2_wide lin3xj5_kid lin3xk0_kid lin3xk4_wide lin3xk6_level lin3xm2_line lin3xm2_reg lin3xm8_reg lin3xm9_wide lin3xn0_reg lin3xo1_reg lin3xp0_reg lin3xp1_reg lin3xp7_reg lin3xq3_reg lin3xr3_reg lin3y03_kid lin3y03_level lin3y04_kid lin3y04_level.
From L3 Require Import lin3e221_loop lin3e35_kap lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Ltac hd e := match e with ?f _ => hd f | _ => e end.
Ltac unf_r H := match type of H with ?e=true => let h:=hd e in match h with
 | @lin3ex1_branch.switchT => unfold lin3ex1_branch.switchT in H
 | @lin3ex4_all.allT => unfold lin3ex4_all.allT in H
 | @lin3ex4_kid.kidX => unfold lin3ex4_kid.kidX in H
 | @lin3ex4_kid.kidY => unfold lin3ex4_kid.kidY in H
 | @lin3ex4_kid.kidO => unfold lin3ex4_kid.kidO in H
 | @lin3ex4_reg.prodT => unfold lin3ex4_reg.prodT in H
 | @lin3ex4_wide.kidW => unfold lin3ex4_wide.kidW in H
 | @lin3ex4_wide.allW => unfold lin3ex4_wide.allW in H
 | @lin3exr_cond.allR8 => unfold lin3exr_cond.allR8 in H
 | @lin3x54_level.regT1 => unfold lin3x54_level.regT1 in H
 | @lin3x65_level.regT3 => unfold lin3x65_level.regT3 in H
 | @lin3x92_level.regT5 => unfold lin3x92_level.regT5 in H
 | @lin3xd7_reg.lowLevelT => unfold lin3xd7_reg.lowLevelT in H
 | @lin3xd8_reg.allR => unfold lin3xd8_reg.allR in H
 | @lin3xd9_reg.commonM => unfold lin3xd9_reg.commonM in H
 | @lin3xd9_reg.prodM => unfold lin3xd9_reg.prodM in H
 | @lin3xe0_reg.commonL => unfold lin3xe0_reg.commonL in H
 | @lin3xe0_reg.prodL => unfold lin3xe0_reg.prodL in H
 | @lin3xe2_reg.uniLevelT => unfold lin3xe2_reg.uniLevelT in H
 | @lin3xe4_kid.commonM => unfold lin3xe4_kid.commonM in H
 | @lin3xe4_kid.kidM => unfold lin3xe4_kid.kidM in H
 | @lin3xe6_reg.wideLowT => unfold lin3xe6_reg.wideLowT in H
 | @lin3xe9_reg.zeroR => unfold lin3xe9_reg.zeroR in H
 | @lin3xf1_reg.pass2T => unfold lin3xf1_reg.pass2T in H
 | @lin3xf5_kid.kidG => unfold lin3xf5_kid.kidG in H
 | @lin3xf5_kid.kidGO => unfold lin3xf5_kid.kidGO in H
 | @lin3xf5_kid.goneAll => unfold lin3xf5_kid.goneAll in H
 | @lin3xf5_reg.goneR => unfold lin3xf5_reg.goneR in H
 | @lin3xf5_reg.overAll => unfold lin3xf5_reg.overAll in H
 | @lin3xg0_reg.swT => unfold lin3xg0_reg.swT in H
 | @lin3xh0_reg.newR => unfold lin3xh0_reg.newR in H
 | @lin3xh0_reg.newK => unfold lin3xh0_reg.newK in H
 | @lin3xh0_reg.oldKid => unfold lin3xh0_reg.oldKid in H
 | @lin3xh0_reg.allR2 => unfold lin3xh0_reg.allR2 in H
 | @lin3xh1_reg.highT => unfold lin3xh1_reg.highT in H
 | @lin3xi2_reg.zeroLevelT => unfold lin3xi2_reg.zeroLevelT in H
 | @lin3xi9_reg.shT => unfold lin3xi9_reg.shT in H
 | @lin3xj5_kid.kidH => unfold lin3xj5_kid.kidH in H
 | @lin3xk0_kid.kidXL => unfold lin3xk0_kid.kidXL in H
 | @lin3xk0_kid.kidYL => unfold lin3xk0_kid.kidYL in H
 | @lin3xk0_kid.kidOL => unfold lin3xk0_kid.kidOL in H
 | @lin3xk0_kid.kidHL => unfold lin3xk0_kid.kidHL in H
 | @lin3xk0_kid.kidL => unfold lin3xk0_kid.kidL in H
 | @lin3xk0_kid.allC => unfold lin3xk0_kid.allC in H
 | @lin3xm2_reg.allR3 => unfold lin3xm2_reg.allR3 in H
 | @lin3xm8_reg.twoLeanR => unfold lin3xm8_reg.twoLeanR in H
 | @lin3xm8_reg.twoLeanOver => unfold lin3xm8_reg.twoLeanOver in H
 | @lin3xn0_reg.leanF => unfold lin3xn0_reg.leanF in H
 | @lin3xn0_reg.leanOver => unfold lin3xn0_reg.leanOver in H
 | @lin3xn0_reg.allR4 => unfold lin3xn0_reg.allR4 in H
 | @lin3xo1_reg.allR5 => unfold lin3xo1_reg.allR5 in H
 | @lin3xp0_reg.threeWideR => unfold lin3xp0_reg.threeWideR in H
 | @lin3xp0_reg.threeOver => unfold lin3xp0_reg.threeOver in H
 | @lin3xp1_reg.oneAnyR => unfold lin3xp1_reg.oneAnyR in H
 | @lin3xp1_reg.oneAnyOver => unfold lin3xp1_reg.oneAnyOver in H
 | @lin3xp7_reg.highGoneT => unfold lin3xp7_reg.highGoneT in H
 | @lin3xp7_reg.goneOver => unfold lin3xp7_reg.goneOver in H
 | @lin3xq3_reg.kidZ => unfold lin3xq3_reg.kidZ in H
 | @lin3xq3_reg.zeroOver => unfold lin3xq3_reg.zeroOver in H
 | @lin3xr3_reg.allR7 => unfold lin3xr3_reg.allR7 in H
 | @lin3y03_kid.kidT => unfold lin3y03_kid.kidT in H
 | @lin3y03_level.commonT => unfold lin3y03_level.commonT in H
 | @lin3y03_level.regT => unfold lin3y03_level.regT in H
 | @lin3y04_kid.kidT => unfold lin3y04_kid.kidT in H
 | @lin3y04_level.commonT => unfold lin3y04_level.commonT in H
 | @lin3y04_level.regT => unfold lin3y04_level.regT in H
 end end.
Ltac unf_l H := match type of H with ?e=true => let h:=hd e in match h with
 | @lin3ex6u_level.baseF => unfold lin3ex6u_level.baseF in H
 | @lin3exe_occ.levelF => unfold lin3exe_occ.levelF in H
 | @lin3exe_one.lineOneT => unfold lin3exe_one.lineOneT in H
 | @lin3exe_zero.liftZeroF => unfold lin3exe_zero.liftZeroF in H
 | @lin3exeb_level.liftAllF => unfold lin3exeb_level.liftAllF in H
 | @lin3exeb_short.shortBase => unfold lin3exeb_short.shortBase in H
 | @lin3exeb_short.shortLineF => unfold lin3exeb_short.shortLineF in H
 | @lin3xf3_level.crossLineF => unfold lin3xf3_level.crossLineF in H
 | @lin3xf3_olevel.headO => unfold lin3xf3_olevel.headO in H
 | @lin3xf3_olevel.lowLineF => unfold lin3xf3_olevel.lowLineF in H
 | @lin3xf3_qlevel.headO => unfold lin3xf3_qlevel.headO in H
 | @lin3xf3_qlevel.lowOneF => unfold lin3xf3_qlevel.lowOneF in H
 | @lin3xf4_level.baseFU => unfold lin3xf4_level.baseFU in H
 | @lin3xf4_level.lineLowF => unfold lin3xf4_level.lineLowF in H
 | @lin3xg2_branch.extG => unfold lin3xg2_branch.extG in H
 | @lin3xg2_dates.lineDatesF => unfold lin3xg2_dates.lineDatesF in H
 | @lin3xg2_level.baseG => unfold lin3xg2_level.baseG in H
 | @lin3xg2_level.lineTG => unfold lin3xg2_level.lineTG in H
 | @lin3xg2_level.fourPassG => unfold lin3xg2_level.fourPassG in H
 | @lin3xg2_level.lineG => unfold lin3xg2_level.lineG in H
 | @lin3xg2_wide.lineWideF => unfold lin3xg2_wide.lineWideF in H
 | @lin3xg3_level.baseS => unfold lin3xg3_level.baseS in H
 | @lin3xg3_level.baseSF => unfold lin3xg3_level.baseSF in H
 | @lin3xg3_level.lineSF => unfold lin3xg3_level.lineSF in H
 | @lin3xh0_line.lineAny => unfold lin3xh0_line.lineAny in H
 | @lin3xh0_line.allL2 => unfold lin3xh0_line.allL2 in H
 | @lin3xh4_wide.shortG => unfold lin3xh4_wide.shortG in H
 | @lin3xh4_wide.shortLineF => unfold lin3xh4_wide.shortLineF in H
 | @lin3xi3_level.collS => unfold lin3xi3_level.collS in H
 | @lin3xj2_wide.fourLeanG => unfold lin3xj2_wide.fourLeanG in H
 | @lin3xj2_wide.leanLine => unfold lin3xj2_wide.leanLine in H
 | @lin3xj2_wide.leanOver => unfold lin3xj2_wide.leanOver in H
 | @lin3xk4_wide.collG => unfold lin3xk4_wide.collG in H
 | @lin3xk4_wide.dateG => unfold lin3xk4_wide.dateG in H
 | @lin3xk4_wide.stopsG => unfold lin3xk4_wide.stopsG in H
 | @lin3xk4_wide.priceLine => unfold lin3xk4_wide.priceLine in H
 | @lin3xk4_wide.priceOver => unfold lin3xk4_wide.priceOver in H
 | @lin3xk6_level.baseTN => unfold lin3xk6_level.baseTN in H
 | @lin3xk6_level.lineRowL => unfold lin3xk6_level.lineRowL in H
 | @lin3xk6_level.rowOver => unfold lin3xk6_level.rowOver in H
 | @lin3xm2_line.collOver => unfold lin3xm2_line.collOver in H
 | @lin3xm2_line.lineAll => unfold lin3xm2_line.lineAll in H
 | @lin3xm2_line.allL3 => unfold lin3xm2_line.allL3 in H
 | @lin3xm9_wide.twoLeanG => unfold lin3xm9_wide.twoLeanG in H
 | @lin3xm9_wide.twoLine => unfold lin3xm9_wide.twoLine in H
 | @lin3xm9_wide.twoOver => unfold lin3xm9_wide.twoOver in H
 | @lin3xm9_wide.allL4 => unfold lin3xm9_wide.allL4 in H
 end end.

Lemma size3 k z r : lin3y03_level.sizeT k z r=true -> (Z.of_nat z+16<=1000000)%Z.
Proof. unfold lin3y03_level.sizeT. intro H. do 5 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). exact (proj1 (Z.leb_le _ _) H). Qed.
Lemma size4 k z r : lin3y04_level.sizeT k z r=true -> (Z.of_nat z+16<=1000000)%Z.
Proof. unfold lin3y04_level.sizeT. intro H. do 5 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). exact (proj1 (Z.leb_le _ _) H). Qed.

Lemma sizeU k z r : lin3xe2_reg.uniSizeT k z r=true -> (Z.of_nat z+16<=1000000)%Z.
Proof. unfold lin3xe2_reg.uniSizeT. intro H. apply both in H. destruct H as (H & _). apply both in H. destruct H as (_ & H). exact (proj1 (Z.leb_le _ _) H). Qed.
Lemma classL N r : lin3ex6u_base.classT N r=true -> (Z.of_nat (level N)<=1072000000)%Z.
Proof. unfold lin3ex6u_base.classT. intro H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). exact (proj1 (Z.leb_le _ _) H). Qed.
Lemma classO N r : lin3exe_occ.classO N r=true -> (Z.of_nat (level N)<=1072000000)%Z.
Proof. unfold lin3exe_occ.classO. intro H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). exact (proj1 (Z.leb_le _ _) H). Qed.
(* finds the capped conjunct in every branch: splits `if`s and matches, unfolds only the listed checkers *)
Ltac find unf H := cbv zeta beta in H; lazymatch type of H with
 | lin3y03_level.sizeT ?k ?z ?r=true => exact (size3 k z r H)
 | lin3y04_level.sizeT ?k ?z ?r=true => exact (size4 k z r H)
 | lin3xe2_reg.uniSizeT ?k ?z ?r=true => exact (sizeU k z r H)
 | lin3ex6u_base.classT ?N ?r=true => exact (classL N r H)
 | lin3exe_occ.classO ?N ?r=true => exact (classO N r H)
 | false=true => discriminate H
 | (if ?b then ?x else false)=true => apply both in H;let A:=fresh "A" in destruct H as (A & H);first [find unf A|find unf H]
 | (if ?b then true else ?y)=true => let E:=fresh "E" in destruct b eqn:E;[clear H;find unf E|clear E;find unf H]
 | (if ?b then ?x else ?y)=true => destruct b;find unf H
 | (match ?t with _=>_ end)=true => destruct t;find unf H
 | _ => unf H;find unf H end.
Theorem cap_reg n0 z t : lin3exr_cond.allR8 n0 z t=true -> (Z.of_nat z+16<=1000000)%Z.
Proof. intro H. find unf_r H. Qed.
Theorem cap_allR7 n0 z t : lin3xr3_reg.allR7 n0 z t=true -> (Z.of_nat z+16<=1000000)%Z.
Proof. intro H. exact (cap_reg n0 z t (lin3exr_cond.keep_allR7 n0 z t H)). Qed.
Theorem cap_line N t : lin3xm9_wide.allL4 N t=true -> (Z.of_nat (level N)<=1072000000)%Z.
Proof. intro H. find unf_l H. Qed.
(* in levels: a regular or child level above 999991 and a line level above 1072000000 has no table at all *)
Theorem cover_reg k : k mod 4<>1 -> lin3exr_cond.coverK k -> (Z.of_nat k<=999991)%Z.
Proof.
 intros M C. unfold lin3exr_cond.coverK in C. destruct (Nat.eqb_spec (k mod 4) 1) as [E|_];[exfalso;exact (M E)|]. destruct C as (t & T). apply cap_reg in T. clear - T. lia.
Qed.
Theorem cover_line k : k mod 4=1 -> 9<=k -> lin3exr_cond.coverK k -> (Z.of_nat k<=1072000000)%Z.
Proof.
 intros M K C. unfold lin3exr_cond.coverK in C. rewrite M in C. cbn [Nat.eqb] in C. destruct C as (t & T). apply cap_line in T. unfold level in T. clear - T K. lia.
Qed.
Lemma beyond k0 i : i<4 -> exists k,k0<=k /\ k mod 4=i /\ (1072000000<Z.of_nat k)%Z.
Proof.
 intro I. exists (i+(k0+Z.to_nat 1072000001)*4). split;[clear;lia|]. split;[rewrite Nat.Div0.mod_add;exact (Nat.mod_small _ _ I)|].
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_add,Z2Nat.id by (clear;lia). clear. lia.
Qed.
(* on EACH of the four routes "a table for every level from k0 on" is false for tonight's checkers, whatever the width of the numbers *)
Theorem cover_vacuous k0 i : i<4 -> ~(forall k,k0<=k -> k mod 4=i -> lin3exr_cond.coverK k).
Proof.
 intros I H. destruct (beyond k0 i I) as (k & L & M & B). specialize (H k L M). destruct (Nat.eq_dec i 1) as [->|N].
 - pose proof (cover_line k M ltac:(clear - B;lia) H) as C. clear - B C. lia.
 - pose proof (cover_reg k ltac:(rewrite M;exact N) H) as C. clear - B C. lia.
Qed.
