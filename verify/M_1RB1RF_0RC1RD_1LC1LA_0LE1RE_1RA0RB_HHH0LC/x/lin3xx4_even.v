(* lin3xx4_even (lin3xx4, 2026-12-25): THE 2-ADIC CONGRUENCE OF THE ROOT'S CONTACT AT AN EVEN DATE (twin of lin3xx0_contact, same proof).
   contact_two_adic_even : C = rootDate k even: 2^(8C) divides 3 contact + 1192 4^k + 23   (C = 2a, marker a, a dates of lam2 = 2^16 1021^2).
   contact_not_toll_even : the contact is never within W of the toll from below when 3 W + 640 4^k + 123 < 2^(8C).  Level a variable.  Not a statement that the machine never halts. *)
From Coq Require Import ZArith Arith Lia Znumtheory.
From L3 Require lin3xx0_contact lin3xx0_root lin3e42_fast lin3e38_lvl lin3e38_sz lin3e227_upper lin3e223_place lin3e20_zone lin3ex5_tie lin3e38_k2 lin3e573_order lin3e255_tick lin3e257_measured lin3x05_guard lin3e555_order lin3e259_index lin3exg_class lin3e35_hcr lin3e83_law lin3e41_tow lin3e27_geo lin3e671_law lin3e35_kap lin3e504_hist.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation C k := (lin3e671_law.rootDate k).
Local Notation contact := lin3x05_guard.contact.
Local Notation P k := (lin3e223_place.upperP k).
Lemma even_window k : (7<=k)%nat -> (C k mod 2=0)%nat -> exists a,2<=a /\ 16*a+18<=lin3e83_law.pK k /\ Z.of_nat (C k)=2*a.
Proof.
 intros K Ev. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (_ & Ra).
 exists a. split;[exact A2|]. split;[exact Ra|]. clear W. destruct ev.
 - rewrite Dt. lia.
 - exfalso. rewrite Dt in Ev. replace (2*a+1) with (2*a+1) in Ev by ring.
   assert (E:(Z.to_nat (2*a+1)=2*Z.to_nat a+1)%nat) by lia. rewrite E in Ev.
   rewrite Nat.add_comm,Nat.mul_comm,Nat.Div0.mod_add in Ev. discriminate.
Qed.
Lemma jz_even (c:nat) a : 0<=a -> Z.of_nat c=2*a -> (lin3e259_index.markerAt 2 c<=c)%nat /\ Z.of_nat (c-lin3e259_index.markerAt 2 c)=a.
Proof.
 intros A Cz. unfold lin3e259_index.markerAt. assert (E:(c=2*Z.to_nat a)%nat) by lia. subst c.
 replace (2-2+(2*Z.to_nat a+1)/2)%nat with (Z.to_nat a)%nat. 2:{ rewrite Nat.sub_diag,Nat.add_0_l. apply (Nat.div_unique _ _ _ 1);lia. }
 lia.
Qed.
Lemma cap_div_even k a : (7<=k)%nat -> 0<=a -> Z.of_nat (C k)=2*a -> (2^(16*a) | lin3e38_k2.kap2K k+(lin3e27_geo.lam2-1)*contact k).
Proof.
 intros K A Cz. destruct (jz_even (C k) a A Cz) as (Le & Cj).
 pose proof (lin3xx0_contact.t2 k ltac:(lia) Le) as M. rewrite lin3xx0_contact.mm4,lin3xx0_contact.t3,lin3xx0_contact.mm2 in M. unfold lin3e555_order.gainAt in M. rewrite Cj in M.
 rewrite Z.add_comm,M. apply lin3xx0_contact.lam_div. exact A.
Qed.
Theorem contact_two_adic_even k : (7<=k)%nat -> (C k mod 2=0)%nat -> (2^(8*Z.of_nat (C k)) | 3*contact k+1192*4^Z.of_nat k+23).
Proof.
 intros K Ev. destruct (even_window k K Ev) as (a & A2 & Ra & Cz). rewrite Cz. replace (8*(2*a)) with (16*a) by ring.
 pose proof (cap_div_even k a K ltac:(lia) Cz) as D1.
 destruct (lin3xx0_contact.kap_lin k (contact k) ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (lin3e35_kap.PbK k)=lin3e83_law.pK k+1) by (unfold lin3e35_kap.PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*lin3e83_law.pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 set (B:=12240*4^Z.of_nat (S (lin3e35_kap.PK k))+2040*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))-510*4^Z.of_nat (S (2*lin3e35_kap.PK k+4))+30600*2^Z.of_nat (lin3e35_kap.PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;lia. - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (lin3e35_kap.PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*contact k+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*contact k+1192*4^Z.of_nat k+23)=3*(255*(contact k-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (lin3xx0_contact.ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
Qed.
Lemma two_room_even k : (7<=k)%nat -> (C k mod 2=0)%nat -> 0<=8*Z.of_nat (C k)<=2*Z.of_nat (P k)+5.
Proof.
 intros K Ev. destruct (even_window k K Ev) as (a & A2 & Ra & Cz). rewrite Cz.
 assert (Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e83_law.pK;lia). lia.
Qed.
Theorem contact_toll_far_even k : (7<=k)%nat -> (C k mod 2=0)%nat ->
 2^(8*Z.of_nat (C k))<=Z.abs (3*(lin3e227_upper.tollL (P k)-contact k)-640*4^Z.of_nat k-123).
Proof.
 intros K Ev. pose proof (two_room_even k K Ev) as R. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 pose proof (lin3e38_sz.UK_R (P k) Rg) as T. pose proof (lin3e38_sz.L_A (P k) Rg) as LA.
 apply (lin3xx0_root.toll_far (8*Z.of_nat (C k)) (Z.of_nat k) (Z.of_nat (P k)) (contact k));[lia|lia|lia|lia|exact (lin3xx0_contact.upper_u k ltac:(lia))| |exact (contact_two_adic_even k K Ev)].
 unfold lin3e227_upper.tollL. rewrite T,Z.pow_add_r by lia. change (4^1) with 4. lia.
Qed.
Theorem contact_not_toll_even k W : (7<=k)%nat -> (C k mod 2=0)%nat -> 0<=W -> 3*W+640*4^Z.of_nat k+123<2^(8*Z.of_nat (C k)) ->
 contact k<lin3e227_upper.tollL (P k) -> W<lin3e227_upper.tollL (P k)-contact k.
Proof.
 intros K Ev W0 H L. pose proof (contact_toll_far_even k K Ev) as F. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (lin3e227_upper.tollL (P k)-contact k)) as [M|M];[exact M|exfalso]. lia.
Qed.
