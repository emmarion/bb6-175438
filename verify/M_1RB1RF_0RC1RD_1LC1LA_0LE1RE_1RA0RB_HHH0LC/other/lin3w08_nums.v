From L3 Require lin3e555_order.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3w08_pow.
Local Open Scope Z_scope.
Local Opaque Z.pow lamT.
Lemma le_one i p X : geT (powD (lamD i) p) X=true -> 2^X<=lamT i^Zpos p.
Proof. exact (ge_two _ _ _ (powD_ok _ _ p (lamD_ok i))). Qed.
Lemma le_lam i X : geT (lamD i) X=true -> 2^X<=lamT i.
Proof. exact (ge_two _ _ _ (lamD_ok i)). Qed.
Ltac gup := apply gain_lt;[discriminate|vm_compute;reflexivity].
Ltac gdn := apply gain_ge;[discriminate|vm_compute;reflexivity].
Ltac gpw := apply le_one;vm_compute;reflexivity.
Lemma le_far i p X Y : 0<=X<=Y -> geT (powD (lamD i) p) Y=true -> 2^X<=lamT i^Zpos p.
Proof. intros H G. apply (Z.le_trans _ (2^Y));[apply Z.pow_le_mono_r;lia|exact (le_one i p Y G)]. Qed.
Ltac gl1 := apply le_lam;vm_compute;reflexivity.
Lemma gain_is i u k a b : Z.of_nat k=a -> Z.of_nat (u-k)=b -> lin3e555_order.gainAt (lamT i) u k=muL (lamT i)^a*lamT i^b*1.
Proof. intros A B. unfold lin3e555_order.gainAt. rewrite A,B,Z.mul_1_r. reflexivity. Qed.
Lemma corner_two : muL (lamT 1)^442088155*lamT 1^442088156*1<2^131712329659.
Proof. gup. Qed.
Lemma corner_three : muL (lamT 2)^110336867*lamT 2^110336865*1<2^131712327491.
Proof. gup. Qed.
Lemma toll_two_n : 2^131712329956<=muL (lamT 1)^442088156*lamT 1^442088157*1.
Proof. gdn. Qed.
Lemma toll_3_low : 2^131712328084<=muL (lamT 2)^110336866*lamT 2^110336867*1.
Proof. gdn. Qed.
Lemma toll_3_up : muL (lamT 2)^110336866*lamT 2^110336867*1<2^131712328085.
Proof. gup. Qed.
Lemma toll_4_low : 2^131712322536<=muL (lamT 3)^27572666*lamT 3^27572667*1.
Proof. gdn. Qed.
Lemma toll_4_up : muL (lamT 3)^27572666*lamT 3^27572667*1<2^131712322537.
Proof. gup. Qed.
Lemma toll_5_low : 2^131712299748<=muL (lamT 4)^6892444*lamT 4^6892444*1.
Proof. gdn. Qed.
Lemma toll_5_up : muL (lamT 4)^6892444*lamT 4^6892444*1<2^131712299749.
Proof. gup. Qed.
Lemma toll_6_low : 2^131712191478<=muL (lamT 5)^1723064*lamT 5^1723065*1.
Proof. gdn. Qed.
Lemma toll_6_up : muL (lamT 5)^1723064*lamT 5^1723065*1<2^131712191479.
Proof. gup. Qed.
Lemma toll_7_low : 2^131711791732<=muL (lamT 6)^430762*lamT 6^430762*1.
Proof. gdn. Qed.
Lemma slack_3 : 2^55053117<=lamT 2^92392.
Proof. gpw. Qed.
Lemma slack_4 : 2^13780408<=lamT 3^5772.
Proof. gpw. Qed.
Lemma slack_5 : 2^3468041<=lamT 4^363.
Proof. gpw. Qed.
Lemma slack_6 : 2^917263<=lamT 5^24.
Proof. gpw. Qed.
Lemma slack_7 : 2^215420<=lamT 6^3.
Proof. apply (le_far 6 3 215420 458643);[lia|vm_compute;reflexivity]. Qed.
Lemma slack_8 : 2^53884<=lamT 7^1.
Proof. apply (le_far 7 1 53884 611529);[lia|vm_compute;reflexivity]. Qed.
Lemma slack_9 : 2^13500<=lamT 8^1.
Proof. apply (le_far 8 1 13500 2446121);[lia|vm_compute;reflexivity]. Qed.
Lemma slack_10 : 2^3404<=lamT 9^1.
Proof. apply (le_far 9 1 3404 9784488);[lia|vm_compute;reflexivity]. Qed.
Lemma slack_11 : 2^880<=lamT 10^1.
Proof. apply (le_far 10 1 880 39137959);[lia|vm_compute;reflexivity]. Qed.
Lemma slack_12 : 2^248<=lamT 11^1.
Proof. apply (le_far 11 1 248 156551840);[lia|vm_compute;reflexivity]. Qed.
Lemma lam_2_low : 2^595<=lamT 2.
Proof. gl1. Qed.
Lemma lam_3_low : 2^2387<=lamT 3.
Proof. gl1. Qed.
Lemma lam_4_low : 2^9553<=lamT 4.
Proof. gl1. Qed.
Lemma lam_5_low : 2^38219<=lamT 5.
Proof. gl1. Qed.
