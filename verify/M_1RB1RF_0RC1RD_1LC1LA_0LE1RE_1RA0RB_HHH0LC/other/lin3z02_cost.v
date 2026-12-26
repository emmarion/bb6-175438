From L3 Require lin3e23_end.
From Coq Require Import Lia.
From L3 Require Import lin3e56_memo lin3e53_e3 lin3e53_q3d lin3e17_val lin3e56_k5 lin3e60_c0 lin3e60_k5 lin3e121_c0.
From Coq Require Import List Arith NArith ZArith Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma g1r_gen l x G Fb q g : snd (cyc0V l x G Fb (dtsN q) g) = Z.to_N (Z.of_N g - c0cost (lp l) q x Fb).
Proof. unfold cyc0V. rewrite c0V_eq. reflexivity. Qed.
Lemma g1r_law : g1r = Z.to_N (Z.of_N e3_g - c0cost (lp lv5) 3924 (lin3e23_end.x0N 5) q3_Fb).
Proof. exact (g1r_gen lv5 (lin3e23_end.x0N 5) q3_G q3_Fb 3924 e3_g). Qed.
Lemma log_e3 : (N.log2 e3_g =? 23548)%N = false.
Proof. vm_cast_no_check (eq_refl false). Qed.
Lemma pos_gen (g r a : N) (A B D : bool) : (N.log2 g =? a)%N = false -> (A && (N.log2 (g - r) =? a)%N && B && D)%bool = true -> (0 < r)%N.
Proof.
  intros H H1. apply andb_prop in H1 as [H1 _]. apply andb_prop in H1 as [H1 _]. apply andb_prop in H1 as [_ H1].
  destruct r as [|r]; [|reflexivity]. rewrite N.sub_0_r, H in H1. discriminate.
Qed.
Lemma g1r_pos : (0 < g1r)%N.
Proof. exact (pos_gen _ _ _ _ _ _ log_e3 sizes_e3). Qed.
Lemma win5 : ((4100 <=? q3_Fb)%N && ((q3_Fb - 4) mod 4 <=? 2)%N)%bool = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cost_gen (r Fb gN : N) (k : Z) : r = Z.to_N (Z.of_N gN - k) -> (0 < r)%N -> ((4100 <=? Fb)%N && ((Fb - 4) mod 4 <=? 2)%N)%bool = true ->
  k <= Z.of_N gN /\ Z.to_N (Z.of_N gN - k) = r /\ (4100 <= Fb)%N /\ ((Fb - 4) mod 4 <= 2)%N.
Proof.
  intros E H1 H. apply andb_prop in H as [H3 H4]. apply N.leb_le in H3, H4.
  split; [lia|]. split; [exact (eq_sym E)|]. split; assumption.
Qed.
Theorem cost5 : c0cost (lp lv5) 3924 (lin3e23_end.x0N 5) q3_Fb <= Z.of_N e3_g /\
  Z.to_N (Z.of_N e3_g - c0cost (lp lv5) 3924 (lin3e23_end.x0N 5) q3_Fb) = g1r /\ (4100 <= q3_Fb)%N /\ ((q3_Fb - 4) mod 4 <= 2)%N.
Proof. exact (cost_gen _ _ _ _ g1r_law g1r_pos win5). Qed.
