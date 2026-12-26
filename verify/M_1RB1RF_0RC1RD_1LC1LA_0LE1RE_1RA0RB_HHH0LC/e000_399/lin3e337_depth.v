From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e115_entry lin3e221_full lin3e221_loop lin3e255_depth lin3e259_block lin3e323_stride lin3e325_depth lin3e326_convert lin3e326_suffix lin3e330_generate lin3e334_record lin3e337_keep lin3e337_partial lin3e337_stride lin3e337_turn lin3e36_res lin3e36_resK lin3e37_lean lin3e92_inv lin3e94_trunc lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e221_full lin3e115_entry lin3e36_res lin3e36_resK lin3e94_trunc lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e259_block lin3e326_convert lin3e325_depth lin3e326_suffix lin3e323_stride lin3e255_depth lin3e334_record lin3e330_generate lin3e337_keep lin3e337_turn lin3e337_partial lin3e337_stride.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem keep_phase n N l A Q Z0 c nn :
 let ka:=level n in let h:=indexAt A (Q+2) in let f:=waitingAt A (Q+2) in
 let k:=S (S (pairsAt A Q)) in let a:=basePair ka k+2 in
 fitsK ka nn -> 4<=a<=nn -> mergeOK ka (h+2) (S f) ->
 Saved n N l A Q Z0 c ->
 exists R, Z0 R /\ (L6K ka<=start_gap ka h f)%N /\
 TrL ka a (S f) (start_gap ka h f) [] (start_runs ka h f (emitted ka A Q) R) (pending ka N k l) c.
Proof.
 intros ka h f k a F B [_ [V _]] [_ [R [D H]]].
 set (w:=emitted ka A Q) in *.
 pose proof (start_den ka h f w R) as E.
 fold ka h f k w in H. rewrite E in H.
 pose proof (proj1 H) as I. fold ka k in I.
 assert (X:i4K ka (basePair ka k)=h+2).
 { unfold i4K,basePair,h,indexAt,k,pairsAt in *. lia. }
 assert (V1:valOKh ka (i4K ka (basePair ka k)) (S f+1)).
 { rewrite X. clear -V. unfold valOKh in *. lia. }
 exists R. split; [exact D|].
 exact (pair_trail n N k (S f) _ l (start_runs ka h f w R) c nn F B (le_n_S _ _ (Nat.le_0_l f)) V1 H).
Qed.
Definition final_tail A Q (Z0:list run->Prop) ka nn h f i t ms l dst :=
 exists R, Z0 R /\ TrS ka nn (trlN t ms) (trlG ka (start_gap ka h f) ms)
 [] (generated ka h f i t ms (emitted ka A Q) R) (last_left ka nn l) dst.
Theorem keep_tail n N l A Q Z0 c nn a u t i ms :
 let ka:=level n in let h:=indexAt A (Q+2) in let f:=waitingAt A (Q+2) in
 let k:=S (S (pairsAt A Q)) in
 fitsK ka nn -> 4<=a -> a+2*u=nn -> length ms=u ->
 2*k+1=i0K ka+a -> N=2*k+2*u+1 -> i=i0K ka+(a-2) -> t=S f ->
 mergeOK ka (h+2) (S f) -> expOK i (t+1) ->
 (forall Gx, (L6K ka<=Gx)%N -> trlOK ka i t Gx ms) ->
 Saved n N l A Q Z0 c ->
 exists dst, c -[tm]->* dst /\ final_tail A Q Z0 ka nn h f i t ms l dst.
Proof.
 intros ka h f k F B U Len X Y I T M E Ok H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:basePair ka k+2=a) by (unfold basePair;lia).
 pose proof (keep_phase n N l A Q Z0 c nn F) as R. cbv zeta in R. fold ka k h f in R.
 rewrite C in R. destruct (R ltac:(clear -B U;lia) M H) as (Rt & D & Pay & Start).
 set (g:=start_gap ka h f) in *.
 rewrite (tail_pending ka N l k a u K X Y),U,<-Len,<-T in Start.
 rewrite <-Len in U.
 pose proof (trl_era ka nn K F ms a t g [] (start_runs ka h f (emitted ka A Q) Rt) (last_left ka nn l) c B ltac:(clear -U;lia)) as P.
 cbv zeta in P. rewrite <-I,U in P.
 destruct (P E (Ok g Pay) Start) as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists Rt. exact (conj D End).
Qed.
Definition SavedSpan d :=
 forall n N l v A (b:nat->nat) (D:nat->list run->Prop) (Z0:list run->Prop) Q c t,
 2<=A -> t<turns d ->
 (forall q, Q<=q<Q+t -> ready_at n N v A b q /\ Propagate (level n) v A q b D) ->
 PartialReady n N v A b (Q+t) -> CloseAt (level n) v A (Q+t) b D Z0 ->
 Keep n N l v A Q b D c ->
 exists dst, c -[tm]->+ dst /\ Saved n N l A (Q+t) Z0 dst.
Local Opaque lin3e323_base.RootInv.
Lemma save_span d : KeepSpan (turns d) -> SavedSpan d.
Proof.
 intros Law n N l v A b D Z0 Q c t B L R [J [U [F [T P]]]] C0 H.
 pose proof (fun x=>save_partial n N l v A (Q+t) b D Z0 x B J U F T P C0) as Step.
 destruct (Nat.eq_dec t 0) as [E|E].
 - subst t. rewrite Nat.add_0_r in Step |- *. exact (Step c H).
 - destruct (Law n N l v A b D Q c t B ltac:(lia) R H) as (mid & Run & M).
   destruct (Step mid M) as (dst & Path & End).
   exists dst. exact (conj (progress_trans _ _ _ _ Run Path) End).
Qed.
Definition SavedTail d :=
 forall n N l v A (b:nat->nat) (D:nat->list run->Prop) (Z0:list run->Prop) Q c z nn a u t i ms,
 let ka:=level n in let q:=Q+z in
 let h:=indexAt A (q+2) in let f:=waitingAt A (q+2) in
 let k:=S (S (pairsAt A q)) in
 2<=A -> z<turns d ->
 (forall r, Q<=r<Q+z -> ready_at n N v A b r /\ Propagate (level n) v A r b D) ->
 PartialReady n N v A b q -> CloseAt ka v A q b D Z0 ->
 fitsK ka nn -> 4<=a -> a+2*u=nn -> length ms=u ->
 2*k+1=i0K ka+a -> N=2*k+2*u+1 -> i=i0K ka+(a-2) -> t=S f ->
 expOK i (t+1) ->
 (forall Gx, (L6K ka<=Gx)%N -> trlOK ka i t Gx ms) ->
 Keep n N l v A Q b D c ->
 exists dst, c -[tm]->+ dst /\ final_tail A q Z0 ka nn h f i t ms l dst.
Lemma save_tail d : SavedSpan d -> SavedTail d.
Proof.
 intros Law n N l v A b D Z0 Q c z nn a u t i ms ka q h f k B W R J C0 F U L Len X Y I T E Ok H.
 destruct (Law n N l v A b D Z0 Q c z B W R J C0 H) as (mid & P & S1).
 destruct J as (_ & _ & _ & (_ & M & _) & _).
 destruct (keep_tail n N l A q Z0 mid nn a u t i ms F U L Len X Y I T M E Ok S1) as (dst & Run & End).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ P Run) End).
Qed.
Theorem tracked_depth d : 3<=d -> SavedTail d.
Proof. intro K. exact (save_tail d (save_span d (proj2 (lin3e337_stride.all_depths d K)))). Qed.
