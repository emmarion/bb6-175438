From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e91_chain lin3e96_ind lin3e36_res lin3e36_resK lin3e35_kap lin3e35_hcr lin3e137_cnt.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start_regular n gd R := DthAt (S n) (Fb1R (S n)) false gd R.
Lemma fits_open ka : 6<=ka -> 5<=i0K ka /\ fitsK ka 9.
Proof.
 intro K. pose proof (PZ ka ltac:(lia)).
 pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
 pose proof (pow4_lin ka). pose proof (Nat.div_mod ka 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). unfold fitsK,i0K,PbK. lia.
Qed.
Lemma align_open ka : 6<=ka ->
 (exists a, i0K ka+a=6) <-> ka<=9.
Proof.
 intro K. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)).
 split;[intros [a A];lia|intro;exists (6-(ka/2+2));lia].
Qed.
