From L3 Require lin3e210_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e255_tick.
Import ListNotations.
From L3 Require Import lin3e221_start lin3e264_height lin3e264_layout lin3e257_measured lin3e268_profile lin3e137_cnt.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque higher needs.
Lemma rows_ok ka a b w z m :
 3<=ka -> covered ka (z+m) -> TowD (map (higher ka a b w) (seq z m)).
Proof.
 revert z. induction m as [|m IH];intros z K C;[exact I|].
 cbn [seq map]. split;[apply higher_ok;[exact K|intro L;apply C;lia]|].
 split.
 - destruct m as [|m];[exact I|]. apply higher_adjacent;[exact K|intro L;apply C;lia].
 - apply IH;[exact K|]. replace (S z+m) with (z+S m) by lia. exact C.
Qed.
Lemma all_sizes ka a b w v x u y n :
 3<=ka -> covered ka n ->
 TowD (lowD ka v::d3K ka x u y::map (higher ka a b w) (seq 0 n)).
Proof.
 intros K C. split;[apply root_ok;exact K|].
 split;[apply ch23_K;exact K|]. split;[exact (lvg3_T ka K)|].
 split.
 - destruct n as [|n];[exact I|]. exact (ch34_K ka x u y a b w K).
 - exact (rows_ok ka a b w 0 n K C).
Qed.
Lemma extra_mono b Q Q' : Q<=Q' -> extraCount b Q<=extraCount b Q'.
Proof.
 intro H. unfold extraCount,height. apply Nat.sub_le_mono_r.
 apply Nat.max_le_compat_l. apply le_n_S. apply Nat.div_le_mono;[lia|].
 apply Nat.log2_le_mono. lia.
Qed.
Lemma chunks_five : Z.of_nat count5=1957%Z.
Proof.
 unfold count5. destruct cntF_vals as (_ & E & _).
 rewrite (lin3e210_six.count 2 eq_refl). exact E.
Qed.
