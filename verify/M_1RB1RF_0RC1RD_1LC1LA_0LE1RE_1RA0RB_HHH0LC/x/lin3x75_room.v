From BusyCoq Require TM.
From L3 Require lin3e213_train lin3e216_room.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e221_loop lin3e20_zone lin3e92_crossz.
Import ListNotations.
From L3 Require Import lin3e451_pairs lin3e478_moves lin3e705_trail lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3f01_tight lin3h94_tail lin3v09_head lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent upperP.
Lemma refused_token ka i t :
 3<=ka -> 1<=t -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (tokJ ka (i+2) (t+2)<capK ka)%Z.
Proof.
 intros K T E P. replace (t+2) with (2+t) by lia.
 assert (E2:(0<=lin3e134_tok.expZ (i+2) (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
 pose proof (lin3e134_tok.cross_Y ka K (i+2) (2+t) ltac:(lia) E2) as C.
 rewrite (lin3e134_tok.Yq_i2 ka K i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in C.
 destruct (Z.lt_ge_cases (tokJ ka (i+2) (2+t)) (capK ka)) as [L|L];[exact L|].
 apply C in L. lia.
Qed.
Lemma cap_small ka : (capK ka=8*p4 (PK ka)+27)%Z.
Proof.
 unfold capK. rewrite lin3e83_law.p2_pow,p4_eq.
 replace (4*pK ka+7)%Z with (3+2*Z.of_nat (PK ka))%Z by (unfold pK,PK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma room_token ka i t g :
 3<=ka -> 1<=t -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z ->
 (3*p4 (upperP ka)<=Z.of_N g+2)%Z -> exactRoom ka i t g.
Proof.
 intros K T E P G. unfold exactRoom.
 pose proof (refused_token ka i t K T E P) as C. rewrite cap_small in C.
 pose proof (Z.mul_div_le (tokJ ka (i+2) (t+2)-14) 3 ltac:(lia)) as D.
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in U by lia. rewrite !lin3e213_train.fourS in U.
 pose proof (lin3e213_train.four_pos (PK ka)) as F. lia.
Qed.
Local Opaque upperP.
Theorem finish_crossO_room o n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> exactRoom k i t g ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits Pay Start.
 set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (exact_ready k _ _ v i t g K B D J (or_intror Fits) H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 pose proof (plan_length k (tailOffsetO o m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffsetO o m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAtO. fold m k i.
 replace (turnsLeftO o m h) with (S v) by lia. replace (S v-1) with v by lia.
 exact End.
Qed.
